"""Aplicación local de Gestión de Obra. Ejecutar con Python 3."""

from base64 import b64decode
from datetime import date, datetime, time, timedelta, timezone
from decimal import Decimal, InvalidOperation
from html import escape
import json
from http.cookies import CookieError, SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlencode, urlsplit

from hashlib import pbkdf2_hmac, sha256
from hmac import compare_digest
from pathlib import Path
from os import environ
from threading import BoundedSemaphore
from secrets import token_bytes, token_urlsafe
from re import fullmatch
from sqlite3 import IntegrityError, Row, connect
from threading import Lock
from time import monotonic
from textwrap import wrap
from gzip import compress as gzip_compress
from zlib import compress

ROLES = {"administrativo": "Administrativo", "concreto": "Concreto", "equipos": "Equipos", "obra": "Obra", "sst": "Coordinadora SST"}
SESSION_SECONDS = 8 * 60 * 60
DATA_DIR = Path(environ.get("OBRA_DATA_DIR") or Path(__file__).parent)
DATABASE = DATA_DIR / "usuarios.sqlite3"
EQUIPMENT_DB = DATA_DIR / "equipos.sqlite3"
ADMIN_USERNAME = "admin"
PUBLIC_ORIGIN = (environ.get("PUBLIC_ORIGIN") or environ.get("RENDER_EXTERNAL_URL") or "").rstrip("/")
LOGIN_SLOTS = BoundedSemaphore(3)
LEGACY_ADMIN = "administrativo"


def role_of(username):
    if username == ADMIN_USERNAME:
        return "administrativo"
    with connect(DATABASE) as db:
        row = db.execute("SELECT area FROM users WHERE username=?", (username,)).fetchone()
    return row[0] if row and row[0] in ("equipos","obra","sst") else "concreto"


def password_hash(password, salt):
    return pbkdf2_hmac("sha256", password.encode("utf-8"), salt, 600_000)


class Accounts:
    def __init__(self, database=DATABASE, admin_password=None):
        self.database = database
        self.login_attempts = {}
        self.sessions = {}
        self.lock = Lock()
        self.new_credentials = {}
        self.unknown_salt = token_bytes(16)
        with connect(database) as connection:
            connection.execute("BEGIN IMMEDIATE")
            connection.execute("""
                CREATE TABLE IF NOT EXISTS users (
                    username TEXT PRIMARY KEY,
                    salt BLOB NOT NULL,
                    password_hash BLOB NOT NULL
                )
            """)
            columns = {row[1] for row in connection.execute("PRAGMA table_info(users)")}
            if "signature" not in columns:
                connection.execute("ALTER TABLE users ADD COLUMN signature TEXT NOT NULL DEFAULT ''")
            if "machine" not in columns:
                connection.execute("ALTER TABLE users ADD COLUMN machine TEXT NOT NULL DEFAULT ''")
            if "area" not in columns:
                connection.execute("ALTER TABLE users ADD COLUMN area TEXT NOT NULL DEFAULT 'concreto'")
                connection.execute("UPDATE users SET area='equipos' WHERE username='equipos'")
            connection.execute("UPDATE users SET area='obra' WHERE username='obra' AND area!='obra'")
            existing_admin = connection.execute("SELECT salt, password_hash FROM users WHERE username=?", (ADMIN_USERNAME,)).fetchone()
            if not 12 <= len(admin_password or "") <= 128:
                raise ValueError("Configura OBRA_ADMIN_PASSWORD con una contraseña de 12 a 128 caracteres.")
            if existing_admin is None or not compare_digest(password_hash(admin_password, existing_admin[0]), existing_admin[1]):
                salt = token_bytes(16)
                connection.execute(
                    "INSERT INTO users (username, salt, password_hash) VALUES (?, ?, ?) ON CONFLICT(username) DO UPDATE SET salt=excluded.salt,password_hash=excluded.password_hash",
                    (ADMIN_USERNAME, salt, password_hash(admin_password, salt)),
                )

            for area in ("equipos","obra","sst"):
                connection.execute("INSERT OR IGNORE INTO users(username,salt,password_hash,area) VALUES(?,?,?,?)",
                                   (area, token_bytes(16), bytes(32), area))

    def assigned_machine(self, username):
        with connect(self.database) as db:
            row = db.execute("SELECT machine FROM users WHERE username=? AND area='equipos'",(username,)).fetchone()
        return row[0] if row and row[0] in EQUIPMENT else ""

    def permits_machine(self, username, key):
        return key in EQUIPMENT and (username == ADMIN_USERNAME or self.assigned_machine(username) == key)

    @staticmethod
    def validate_machine(area, machine):
        if area != "equipos":
            return ""
        if machine not in EQUIPMENT:
            raise ValueError("Selecciona el equipo asignado al operario.")
        return machine

    def configure_area(self, username, area, password, machine=""):
        machine = self.validate_machine(area, machine)
        if username in (ADMIN_USERNAME, LEGACY_ADMIN) or area not in ("equipos","obra","sst"):
            raise ValueError("Selecciona una cuenta operativa y su área.")
        if area == "sst" and username != "sst":
            raise ValueError("Acceso reservado a la cuenta sst.")
        if username in ("concreto","equipos","obra","sst") and username != area:
            raise ValueError("Las cuentas de área tienen un módulo fijo.")
        if password and (not 8 <= len(password) <= 128 or not password.strip()):
            raise ValueError("La contraseña debe tener de 8 a 128 caracteres.")
        with connect(self.database) as db:
            db.execute("BEGIN IMMEDIATE")
            old = db.execute("SELECT area FROM users WHERE username=?", (username,)).fetchone()
            if not password and db.execute("SELECT 1 FROM users WHERE username=? AND password_hash=?", (username,bytes(32))).fetchone():
                raise ValueError("Asigna una contraseña inicial para activar la cuenta.")
            if old and old[0]=="concreto": raise ValueError("Cuenta de otro sistema.")
            if db.execute("UPDATE users SET area=?,machine=? WHERE username=?", (area,machine,username)).rowcount != 1:
                raise ValueError("Cuenta desconocida.")
            if password:
                salt = token_bytes(16)
                db.execute("UPDATE users SET salt=?,password_hash=? WHERE username=?",
                           (salt,password_hash(password,salt),username))
        with self.lock:
            for key, session in list(self.sessions.items()):
                if session[0] == username:
                    del self.sessions[key]

    def create_operator(self, username, password, signature="", area="", machine=""):
        machine = self.validate_machine(area, machine)
        if area not in ("equipos","obra") or username == "sst":
            raise ValueError("Selecciona el área de trabajo.")
        if not fullmatch(r"[a-z0-9][a-z0-9_.-]{2,39}", username):
            raise ValueError("Usa entre 3 y 40 caracteres: letras sin tilde, números, punto, guion o guion bajo.")
        if username in (ADMIN_USERNAME, LEGACY_ADMIN):
            raise ValueError("Este nombre de usuario está reservado.")
        if not 8 <= len(password) <= 128 or not password.strip():
            raise ValueError("Usa una contraseña de entre 8 y 128 caracteres.")
        signature = ""
        salt = token_bytes(16)
        try:
            with connect(self.database) as connection:
                connection.execute(
                    "INSERT INTO users (username, salt, password_hash, signature, area, machine) VALUES (?, ?, ?, ?, ?, ?)",
                    (username, salt, password_hash(password, salt), signature, area, machine),
                )
        except IntegrityError:
            raise ValueError("Ya existe un usuario con ese nombre.") from None

    def usernames(self):
        with connect(self.database) as connection:
            return [row[0] for row in connection.execute(
                "SELECT username FROM users WHERE username <> ? ORDER BY username",
                (LEGACY_ADMIN,),
            )]

    def signed_usernames(self):
        with connect(self.database) as connection:
            return {row[0] for row in connection.execute("SELECT username FROM users WHERE signature <> ''")}

    def verify_password(self, username, password):
        if not password or len(username) > 40 or len(password) > 128:
            return False
        with connect(self.database) as connection:
            row = connection.execute(
                "SELECT salt, password_hash FROM users WHERE username = ? AND username <> ?",
                (username, LEGACY_ADMIN),
            ).fetchone()
        salt, expected = row or (self.unknown_salt, bytes(32))
        return compare_digest(password_hash(password, salt), expected) and row is not None

    def allow_login(self, client):
        now = monotonic()
        with self.lock:
            self.login_attempts = {key: item for key, item in self.login_attempts.items() if item[0] > now}
            if client not in self.login_attempts and len(self.login_attempts) >= 4096:
                return False
            expiry, count = self.login_attempts.get(client, (now + 60, 0))
            if count >= 12:
                return False
            self.login_attempts[client] = (expiry, count + 1)
            return True

    def login(self, username, password, previous_token):
        if not self.verify_password(username, password):
            return None
        token = token_urlsafe(32)
        now = monotonic()
        with self.lock:
            self.sessions = {
                key: value for key, value in self.sessions.items() if value[1] > now
            }
            self.sessions.pop(previous_token, None)
            self.sessions[token] = (username, now + SESSION_SECONDS)
        return token

    def current_user(self, token):
        with self.lock:
            session = self.sessions.get(token)
            if session and session[1] > monotonic():
                return session[0]
            self.sessions.pop(token, None)
        return None

    def logout(self, token):
        with self.lock:
            self.sessions.pop(token, None)

EQUIPMENT_HUB = "/herramienta-y-equipos"
EQUIPMENT_SECTIONS = ("/herramientas", "/equipos")
MODULES = {

    "/obra": ("Actividades de Obra", "▥"),
    EQUIPMENT_HUB: ("Herramienta y equipos", "⚙"),
    "/herramientas": ("Herramientas", "⚒"),
    "/equipos": ("Equipo", "⚙"),
    "/sst": ("Preoperacionales SST", "✓"),
}

MODULE_DESCRIPTIONS = {
    EQUIPMENT_HUB: "Accede a los preoperacionales, el historial y las alertas.",
    "/sst": "Consulta las inspecciones por fecha y descarga el PDF diario de equipos y herramientas.",

    "/herramientas": "Preoperacionales de herramientas de mano por oficio.",
    "/equipos": "Consulta el estado de los equipos, completa checklists y revisa alertas.",
    "/obra": "Programa actividades, registra cortes y consolida informes de obra.",
}

MODULE_ACCESS = {
    "sst": frozenset({"/sst"}),
    "administrativo": frozenset(MODULES) - {"/sst"},
    "concreto": frozenset(),
    "obra": frozenset({"/obra"}),
    "equipos": frozenset({"/equipos", EQUIPMENT_HUB}),
}

STYLE = """
* { box-sizing: border-box; }
body { margin: 0; background: #fff2e3; color: #32190c; font: 1rem/1.5 system-ui, sans-serif; }
header { background: #32190c; color: white; padding: 1rem max(1.25rem, calc((100vw - 68rem)/2)); font-weight: 750; }
main { max-width: 70.5rem; margin: auto; padding: clamp(2rem, 7vw, 5rem) 1.25rem; }
h1 { font-size: clamp(2.25rem, 5.5vw, 4rem); line-height: 1.05; letter-spacing: -.055em; margin: 0; }
p { color: #763400; }
nav { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 1rem; margin-top: 2.25rem; }
.card, .module { background: white; border: 1px solid #ffe6cb; border-radius: 1rem; padding: 1.5rem; }
.card { display: grid; gap: 1.75rem; color: inherit; text-decoration: none; min-height: 12rem; align-content: space-between; box-shadow: 0 5px 16px #32190c09; }
.card:hover { border-color: #a94700; }
a:focus-visible { outline: 3px solid #542900; outline-offset: 4px; }
.icon { width: 3.25rem; height: 3.25rem; border-radius: .8rem; background: #fff2e3; color: #763400; display: grid; place-items: center; font-size: 1.5rem; }
.card:nth-child(2) .icon { background: #faebd8; color: #79480e; }
.card:nth-child(3) .icon { background: #ffe6cb; color: #542900; }
strong { display: block; font-size: 1.6rem; letter-spacing: -.035em; }
.module { margin-top: 1.5rem; }
.module a { color: #542900; font-weight: 700; }
.login { max-width: 27rem; margin-top: 1.5rem; }
.login form { display: grid; gap: .85rem; }
.login label { display: grid; gap: .35rem; font-weight: 650; }
input, button { font: inherit; }
.login input { width: 100%; padding: .7rem; border: 1px solid #a94700; border-radius: .45rem; }
button { background: #542900; color: white; border: 0; border-radius: .45rem; padding: .65rem 1rem; cursor: pointer; }
input:focus-visible, button:focus-visible { outline: 3px solid #542900; outline-offset: 3px; }
.account { display: flex; align-items: center; flex-wrap: wrap; gap: .75rem; margin-top: 1.25rem; }
.error { color: #9b291e; }
@media (max-width: 42rem) {
  nav { grid-template-columns: 1fr; }
  .card { min-height: 0; grid-template-columns: auto 1fr; align-items: center; gap: 1rem; }
}
:root { color-scheme: light; --ink:#32190c; --accent:#542900; --line:#ffe6cb; }
body { color:var(--ink); background:linear-gradient(155deg,#fff2e3,#fffaf5 55%); min-height:100vh; }
header { background:#32190c; border-bottom:4px solid #a94700; padding-block:1.3rem; }
main { padding-top:clamp(1.75rem,4vw,3.25rem); }
h1 { font-size:clamp(2.1rem,5vw,3.4rem); }
h2 { margin:0 0 1.15rem; letter-spacing:-.025em; }
.card,.module { border-color:var(--line); box-shadow:0 12px 28px #5429000c; }
.card:hover { border-color:var(--accent); }
.account { justify-content:space-between; border-bottom:1px solid var(--line); padding-bottom:.85rem; margin-bottom:1.25rem; }
button { background:var(--accent); font-weight:650; }
button:disabled { opacity:.6; cursor:wait; }
.back,.report-actions a { color:var(--accent); font-weight:650; }
.sample-form,dl { display:grid; grid-template-columns:repeat(2,minmax(0,1fr)); gap:1rem; }
.sample-form label { display:grid; gap:.35rem; font-weight:650; min-width:0; }
.sample-form input,.sample-form textarea,.sample-form select { border:1px solid #d39764; border-radius:.55rem; padding:.65rem; width:100%; font:inherit; }
.wide { grid-column:1 / -1; }
.evidence { display:block; max-width:100%; max-height:28rem; object-fit:contain; border-radius:.65rem; }
.evidence[hidden] { display:none; }
.table-wrap { overflow:auto; }
table { border-collapse:collapse; width:100%; }
th,td { text-align:left; padding:.7rem; border-bottom:1px solid var(--line); overflow-wrap:anywhere; }
th { background:#fff2e3; }
dt { font-weight:700; }
dd { margin:.25rem 0 0; overflow-wrap:anywhere; }
[data-result] { font-weight:800; print-color-adjust:exact; -webkit-print-color-adjust:exact; }
[data-result="ok"] { color:#08723d !important; }
[data-result="alert"], .range-alert { color:#bb1024 !important; }
[data-result="pending"] { color:#394354 !important; }
.range-alert { display:block; font-weight:700; font-size:.9rem; }
.measure-photo { display:inline-block; position:relative; max-width:100%; vertical-align:middle; line-height:1; }
.measure-photo > img { display:block; width:auto; height:auto; max-width:100%; max-height:55vh; }
.measure-photo svg { position:absolute; inset:0; width:100%; height:100%; pointer-events:none; }
.measure-photo b { position:absolute; background:white; border-radius:4px; padding:.22em .35em; font-size:1em; white-space:nowrap; transform:translate(8px,-50%); }
.measure-photo b.left { transform:translate(calc(-100% - 8px),-50%); }
#mark-editor { text-align:center; margin-bottom:.7rem; }
#mark-editor .measure-photo { touch-action:none; cursor:crosshair; user-select:none; }
#mark-editor img { pointer-events:none; }
#mark-editor p { margin:.45rem 0; }
#mark-editor .scale-point { position:absolute; width:15px; height:15px; border:2px solid white; border-radius:50%; background:#ed6907; transform:translate(-50%,-50%); box-shadow:0 0 0 1px #69340a; }
#mark-editor .verify-reading { display:flex; align-items:center; gap:.6rem; padding:.8rem; background:#fff2df; text-align:left; }
#mark-editor .verify-reading input { width:1.3rem; min-height:1.3rem; flex:none; }
#mark-editor select { max-width:25rem; margin:auto; }
#estimate { display:block; font-size:1.15rem; margin:.6rem auto; font-weight:700; }
#informe.sample-report .measure-photo img { width:auto; height:auto; max-height:var(--photo-height, 16rem); }
#informe.sample-report .measure-photo b { font-size:9pt; }
#informe.sample-report .sample-report-photos:has(figure:only-child) { grid-template-columns:1fr; }
td.measured-value { white-space:nowrap; font-size:1.1em; }
.reading { font-size:2.7rem; font-weight:800; color:var(--accent); margin:.25rem 0 1rem; }
.notes { white-space:pre-wrap; overflow-wrap:anywhere; }
.sample-group { min-width:0; border:1px solid var(--line); border-radius:.65rem; padding:1rem; }
.sample-group legend { font-weight:750; padding:0 .35rem; }
.report-heading { display:flex; justify-content:space-between; gap:1rem; flex-wrap:wrap; border-bottom:3px solid var(--accent); padding-bottom:.6rem; }
.report-heading h2 { margin-bottom:.25rem; }
.report-heading .reading { margin:0; }
.report-section h3 { background:#fff2e3; padding:.55rem .7rem; margin:1.2rem 0 .65rem; }
.report-section dl { padding:0 .7rem; }
.report-section dd { color:#763400; }
@media print { .report-section h3 { break-after:avoid; } .report-section dl > div { break-inside:avoid; } #informe .report-section dl { break-inside:auto; } }
.report-actions { display:flex; gap:.7rem; flex-wrap:wrap; align-items:center; }
.series { padding:0; list-style:none; }
.series li { display:grid; grid-template-columns:minmax(0,1fr) minmax(4rem,1fr) auto; align-items:center; gap:.6rem; margin:.5rem 0; }
meter { width:100%; }
#informe:fullscreen { overflow:auto; padding:clamp(1.5rem,6vw,5rem); font-size:clamp(1rem,2vw,1.5rem); }
@media(max-width:42rem) { .sample-form,dl { grid-template-columns:1fr; } .module { padding:1rem; } }
@media print {
  body { background:white; }
  header { color:black; background:white; padding:0 0 .6rem; }
  main { padding:0; }
  .account,.report-actions { display:none; }
  #informe { border:0; box-shadow:none; padding:0; }
  .evidence { max-height:9cm; }
  .series li,dl,.evidence { break-inside:avoid; }
}
.equipment-icon { display:block; width:100%; height:7rem; color:#542900; background:#fff2e3; border-radius:.65rem; padding:.35rem; }
.equipment-grid .card { grid-template-columns:1fr; gap:.7rem; }
.check-point { border:1px solid var(--line); border-radius:.6rem; padding:.75rem; min-width:0; display:grid; grid-template-columns:1fr 2fr; gap:.75rem; }
.signature-block { background:#fff2e3; grid-template-columns:repeat(2,minmax(0,1fr)); }
.equipment-checklist { background:#fff; border-color:#f2c294; }
.checklist-brand { display:flex; flex-wrap:wrap; align-items:center; justify-content:space-between;
  gap:.65rem; background:#fff1df; border-left:4px solid #ee850d; padding:.65rem .8rem; border-radius:.5rem; }
.checklist-brand h2 { margin:0; color:#542900; }
.checklist-brand img { width:150px; max-width:100%; height:auto; display:block; }
.concrete-screen { --line:#edc9a8; background:#fffaf5; }
.concrete-screen > header { background:#fff0de; border-bottom:3px solid #ee850d; }
.concrete-screen .site-brand { color:#542900; }
.concrete-screen .site-logo { width:8.5rem; height:auto; }
.concrete-screen .module { background:#fff; border-color:#edc9a8; }
.concrete-screen main :is(button[type=submit],.photo-camera,.mix-photo-button) { background:#a94700; color:#fff; border-color:#a94700; }
.concrete-screen .sample-form .photo-zone,.concrete-screen .mix-photo-zone { background:#fff5e9; border-color:#d59b67; }
.concrete-screen #informe { --report-ink:#3b2416; --report-paper:#fff; --report-dark:#fff0de; --report-line:#edc9a8; --report-panel:#fff0de; }
.concrete-screen #informe .report-heading { color:#542900; border-top-color:#ee850d; }
.concrete-screen #informe :is(.report-heading p,.reading) { color:#754019; }
.concrete-screen #informe .report-section h3 { border-left-color:#ee850d; }
.concrete-screen .report-logo { width:8.5rem; height:auto; max-width:100%; }
@media print { body.concrete-screen { background:#fff; } }

#equipment-inspection .inspection-table :is(th,td) { border-color:#edc9a8; }
#equipment-inspection .inspection-table thead { background:#fff5e9; }
#equipment-inspection .inspection-table :is(.compliance-heading,.compliance-options th) { text-align:center; }
#equipment-inspection .inspection-table .inspection-group th { background:#ffe9cf; }
#equipment-inspection .signature-block { background:#fff7ed; border-color:#edc9a8; }
#equipment-inspection .inspection-table input[type=radio] { accent-color:#b75300; }
#equipment-inspection button[type=submit] { background:#a94700; color:#fff; border-color:#a94700; }
#equipment-inspection { gap:.65rem; }
#equipment-inspection .inspection-meta { grid-template-columns:2fr 1fr 1fr; gap:.55rem; }
#equipment-inspection .check-point { padding:.55rem .7rem; gap:.55rem; }
#equipment-inspection .equipment-check-group { gap:.45rem; }
#equipment-inspection .inspection-table :is(th,td) { padding:.32rem; }
#equipment-inspection .inspection-table table { min-width:32rem; }
@media (max-width:560px) {
  #equipment-inspection .inspection-meta { grid-template-columns:repeat(2,minmax(0,1fr)); }
  #equipment-inspection .inspection-meta label:first-child { grid-column:1 / -1; }
  #equipment-inspection .signature-block { grid-template-columns:repeat(2,minmax(0,1fr)); }
}
.equipment-check-group { display:grid; gap:.75rem; }
.equipment-check-group h3 { background:#ffe6cb; border-left:4px solid #763400; padding:.65rem .8rem; margin:.65rem 0 0; }
.equipment-check-group small { font-weight:500; }
.check-point legend { font-weight:750; padding:0 .35rem; }
@media(max-width:42rem) { .check-point { grid-template-columns:1fr; } }
.equipment-grid { grid-template-columns:repeat(2,minmax(0,1fr)); }
.equipment-state { justify-self:start; font-weight:700; padding:.25rem .6rem; border-radius:.45rem; }
.equipment-state.ok { color:#542900; background:#ffe6cb; }
.equipment-state.pending,.equipment-state.issue { color:#6b4700; background:#fff0cc; }
.equipment-state.critical,.equipment-alert { color:#81241f; background:#fff1ef; }
.equipment-alert { border:2px solid #ba4033; }
.equipment-alert p { color:inherit; }
.check-form { display:grid; gap:.85rem; }
.check-form label { display:grid; gap:.4rem; font-weight:650; }
.check-form .check-row { grid-template-columns:minmax(0,1fr) minmax(10rem,1fr); align-items:center; border-bottom:1px solid var(--line); padding-bottom:.7rem; }
.check-form select,.check-form textarea { width:100%; font:inherit; border:1px solid #d39764; border-radius:.5rem; padding:.55rem; background:white; color:var(--ink); }
details { padding:.75rem 0; border-top:1px solid var(--line); }
summary { cursor:pointer; font-weight:650; }
@media(max-width:42rem) { .equipment-grid,.check-form .check-row { grid-template-columns:1fr; } }

#informe { --report-ink:#32190c; --report-paper:#fff2e3; --report-dark:#32190c; --report-line:#edc9a8; --report-panel:#ffe6cb; color:var(--report-ink); background:var(--report-paper); border-color:var(--report-line); padding:clamp(.85rem,3vw,2.3rem); }
#informe p,#informe dd { color:#542900; }
#informe .report-heading { background:var(--report-dark); border:0; border-top:5px solid #a94700; border-radius:.55rem; padding:1.25rem; color:white; }
#informe .report-heading p { color:#ffe6cb; margin:.25rem 0; }
.site-logo { width:3.1rem; height:3.1rem; object-fit:contain; background:#fff; border-radius:.45rem; }
.login-brand .site-logo { width:5rem; height:5rem; }
.report-logo { width:5.5rem; height:5.5rem; object-fit:contain; background:#fff; border-radius:.35rem; }
.report-brand { font-size:.85rem; font-weight:700; }
.report-id { display:grid; gap:.2rem; align-content:start; font-size:.88rem; }
.report-summary { background:var(--report-panel); display:grid; grid-template-columns:repeat(3,minmax(0,1fr)); gap:.85rem; padding:1rem; margin-top:1rem; border-radius:.55rem; align-items:center; }
.report-summary span,.report-summary b { display:block; overflow-wrap:anywhere; }
.report-summary span { font-size:.86rem; }
#informe .reading { color:#542900; margin:0; }
#informe .report-section h3 { background:var(--report-panel); border-left:4px solid #542900; padding:.55rem .75rem; }
#informe .report-section dl { gap:.45rem 1rem; }
#informe .report-section dl > div { border-bottom:1px solid var(--report-line); padding:.35rem 0 .45rem; min-width:0; }
#informe .report-section .evidence { border:1px solid var(--report-line); }
@media screen and (max-width:42rem) { .report-summary { grid-template-columns:1fr; } }
@media print {
  @page { size:A4; margin:10mm; }
  body, #informe { background:#fff2e3; color:#32190c; print-color-adjust:exact; -webkit-print-color-adjust:exact; }
  body:has(#informe) header, body:has(#informe) main > h1 { display:none; }
  #informe { margin:0; padding:0; font-size:10pt; }
  #informe .report-heading,#informe .report-summary { break-inside:avoid; }
  #informe .report-section dl { grid-template-columns:repeat(2,minmax(0,1fr)); }
}

@media screen {
  :root { --ink:#32190c; --accent:#763400; --line:#ffe6cb; }
  body { background:radial-gradient(ellipse at top right,#ffe6cb 0,transparent 36rem),#fff2e3; }
  header { background:#32190c; border-bottom:3px solid #a94700; }
  .site-brand { color:#fff; text-decoration:none; display:inline-flex; align-items:center; gap:.7rem; font-size:1.1rem; }
  .brand-mark { display:grid; place-items:center; background:#ffe6cb; color:#542900; width:2rem; height:2rem; border-radius:.55rem; font-weight:800; }
  h1 { color:#32190c; }
  .account { background:#ffffffda; border:1px solid var(--line); border-radius:1rem; padding:.65rem .85rem; margin:1rem 0 1.5rem; }
  .account button { background:#fff2e3; color:#542900; border:1px solid #ffe6cb; }
  .account button:hover { background:#ffe6cb; }
  .module-intro { margin:0; max-width:44rem; }
  .dashboard-grid,.equipment-grid { display:grid; gap:1.15rem; margin-top:1.15rem; }
  .dashboard-grid { grid-template-columns:repeat(auto-fit,minmax(min(100%,17rem),1fr)); }
  .equipment-grid { grid-template-columns:repeat(2,minmax(0,1fr)); }
  .interactive-card {
    --card-accent:#542900; --card-tint:#fff2e3;
    display:flex; flex-direction:column; gap:1rem; padding:1.4rem;
    min-height:17rem; border:1px solid var(--line); border-radius:1.35rem;
    background:white; box-shadow:0 .5rem 1.3rem #54290010;
    transition:transform .19s ease,box-shadow .19s ease,border-color .19s ease;
  }
  .interactive-card[data-module="equipos"] { --card-accent:#763400; --card-tint:#fff2e3; }
  .interactive-card[data-module="obra"] { --card-accent:#7b4611; --card-tint:#fbecd9; }
  .card-art {
    width:100%; height:6.65rem; display:grid; place-items:center;
    background:linear-gradient(135deg,var(--card-tint),#fff 160%); color:var(--card-accent);
    border-radius:.9rem; overflow:hidden; border:1px solid #32190c12;
  }
  .card-art .equipment-icon { background:none; color:inherit; height:100%; max-height:6.65rem; max-width:14rem; }
  .module-icon { font-size:3.35rem; line-height:1; }
  .card-art > * { transition:transform .19s ease; }
  .interactive-card strong { line-height:1.12; font-size:clamp(1.35rem,3vw,1.8rem); color:var(--ink); }
  .card-copy { display:grid; gap:.4rem; }
  .card-copy > span { color:#763400; }
  .card-action { display:block; margin-top:auto; padding-top:.8rem; font-weight:750; color:var(--card-accent); border-top:1px solid var(--line); }
  .interactive-card:focus-visible { outline:3px solid #763400; outline-offset:4px; }
  .interactive-card:active { transform:scale(.985); }
  .equipment-grid [hidden],.equipment-controls[hidden],.equipment-empty[hidden] { display:none; }
  .equipment-controls { display:flex; flex-wrap:wrap; gap:.65rem; margin-top:1.1rem; }
  .equipment-controls button { color:#542900; background:#fff; border:1px solid #edc9a8; border-radius:2rem; }
  .equipment-controls button[aria-pressed="true"] { background:#542900; color:#fff; border-color:#542900; }
  .equipment-empty { padding:1rem; background:#fff; border:1px solid var(--line); border-radius:.75rem; }
  @media (hover:hover) {
    .interactive-card:hover { transform:translateY(-5px); border-color:var(--card-accent); box-shadow:0 .95rem 1.8rem #54290025; }
    .interactive-card:hover .card-art > * { transform:scale(1.07); }
  }
  @media (max-width:40rem) {
    .equipment-grid { grid-template-columns:1fr; }
    .interactive-card { min-height:15rem; padding:1.05rem; }
  }
  @media (prefers-reduced-motion:reduce) {
    .interactive-card,.card-art > * { transition:none; }
    .interactive-card:hover,.interactive-card:active,.interactive-card:hover .card-art > * { transform:none; }
  }
}
[hidden] { display:none !important; }
@media screen {
  .app-nav { position:sticky; top:0; z-index:4; background:#fff; border-bottom:1px solid #ffe6cb; box-shadow:0 4px 14px #54290010; }
  .app-nav .nav-links { display:flex; flex-wrap:wrap; gap:.4rem; margin:0 auto; max-width:70.5rem; padding:.55rem 1.25rem; }
  .nav-links a { color:#542900; text-decoration:none; font-weight:650; border-radius:.6rem; padding:.55rem .8rem; }
  .nav-links a:hover { background:#fff2e3; }
  .nav-links a[aria-current] { background:#542900; color:white; }
  .login-screen { min-height:100vh; min-height:100dvh; display:grid; place-items:center; }
  .login-screen main { width:min(100%,29rem); margin:auto; padding:1.25rem; }
  .login-shell { background:#fff; border:1px solid #ffe6cb; border-radius:1.4rem; box-shadow:0 20px 65px #54290022; padding:clamp(1.4rem,5vw,2.4rem); }
  .login-shell h1 { font-size:clamp(2rem,5vw,2.7rem); margin-top:1.25rem; }
  .login-brand { display:flex; align-items:center; gap:.65rem; color:#542900; font-weight:800; }
  .login-shell .login { margin-top:.8rem; }
  .login-shell .login input { border:1px solid #d39764; border-radius:.65rem; min-height:2.8rem; }
  .password-wrap { position:relative; display:block; }
  .password-wrap input { padding-right:3.3rem; }
  .password-wrap .password-toggle { position:absolute; right:.2rem; top:50%; transform:translateY(-50%); display:grid; place-items:center; width:2.6rem; height:2.5rem; padding:0; color:#542900; background:#fff2e3; }
  .password-toggle svg { width:1.25rem; height:1.25rem; }
  .password-toggle[aria-pressed="true"] .eye-slash { display:none; }
  .caps-warning { padding:.55rem .7rem; background:#fff2d7; color:#633e06; border-radius:.5rem; margin:0; font-size:.87rem; }
  .login-submit { min-height:2.9rem; margin-top:.3rem; }
  .interactive-card .card-art { height:8rem; background:linear-gradient(145deg,var(--card-tint),#fff 170%); }
  .card-art .equipment-icon { width:100%; max-width:15rem; height:100%; max-height:7.75rem; padding:.3rem .8rem; }
  .interactive-card:has([data-art="domat"]) { --card-tint:#ffe6cb; }
  .interactive-card:has([data-art="minicargador"]) { --card-tint:#fff0c6; }
  .interactive-card:has([data-art="torre-grua"]) { --card-tint:#fff2e3; }
  .interactive-card:has([data-art="bomba"]) { --card-tint:#fae1e6; }
  @media (max-width:42rem) {
    .app-nav .nav-links { gap:.2rem; padding:.35rem .66rem; }
    .nav-links a { padding:.46rem .57rem; font-size:.87rem; }
  }
}
@media print { .app-nav { display:none; } }
.element-picker { margin:0; min-width:0; border:1px solid var(--line); border-radius:.8rem; padding:.75rem; }
.element-picker legend { font-weight:750; padding:0 .35rem; }
.element-grid { display:grid; grid-template-columns:repeat(auto-fit,minmax(7.65rem,1fr)); gap:.56rem; }
.sample-form .element-card { position:relative; display:grid; justify-items:center; align-content:center; gap:.15rem; padding:.65rem .3rem; background:#fff2e3; border:1px solid #edc9a8; color:#542900; border-radius:.65rem; cursor:pointer; text-align:center; }
.column-picker { min-width:0; border:1px solid #f2caa8; border-radius:12px; padding:.8rem; }
.column-picker > div { display:flex; flex-wrap:wrap; gap:.5rem; }
.column-picker select { flex:1 1 12rem; min-width:0; }
#selected-columns button { background:#fff1e3; color:#8b3900; margin-top:.45rem; padding:.6rem .8rem; box-shadow:none; }
.element-card svg { width:3.75rem; height:3.3rem; }
.sample-form .element-card input { position:absolute; top:.32rem; left:.38rem; width:1rem; height:1rem; accent-color:#763400; }
.element-card:has(:checked) { border:2px solid #763400; background:#ffe6cb; }
.element-card:focus-within { outline:2px solid #763400; outline-offset:2px; }
.concept-preview { background:#fff2e3; border-left:4px solid #763400; padding:.75rem 1rem; border-radius:.4rem; }
.concept-preview p { margin:.3rem 0 0; }
.concrete-row-actions { display:flex; flex-wrap:wrap; align-items:center; gap:.55rem; }
.sample-tip {padding:1rem; margin:.7rem 0; background:#fff4e8; border-left:4px solid #ee7200; border-radius:8px; color:#753406}
.sample-entry:not([hidden]) {display:grid;grid-template-columns:2fr 1fr 1.5fr;gap:1rem;align-items:center;padding:1rem;margin:.75rem 0;border:1px solid #eed5bf;border-radius:16px;overflow-wrap:anywhere;background:white}
.sample-entry h3 {margin:.3rem 0}
.sample-entry small {color:#964200;font-weight:700}
.sample-entry .concrete-row-actions {grid-column:1/-1;border-top:1px solid #f4e5d8;padding-top:.7rem}
@media(max-width:650px){.sample-entry:not([hidden]) {grid-template-columns:1fr 1fr}.sample-entry>div:first-child {grid-column:1/-1}}
.concrete-row-actions form { margin:0; }
button.concrete-delete { background:#fde9e7; color:#8e261b; border:1px solid #e9b6af; }
.concrete-edit { padding:.4rem .65rem; background:#fff2e3; border-radius:.5rem; }
#identificacion-elemento { background:#fff2e3; color:#542900; font-weight:750; }
 .photo-card { min-width:0; margin:0; padding:0 .95rem .95rem; background:#fff; border:1px solid #ffe6cb; border-radius:.85rem; }
.photo-card legend { color:#542900; padding:0 .35rem; font-weight:800; font-size:1rem; }
.sample-form .photo-zone { position:relative; display:grid; place-items:center; min-height:12.4rem; margin:.25rem 0 .72rem; padding:1rem; border:2px dashed #d39764; border-radius:.75rem; background:#fff2e3; cursor:pointer; text-align:center; overflow:hidden; }
.photo-zone:hover,.photo-zone:focus-within { border-color:#763400; background:#fff2e3; }
.photo-zone:focus-within { outline:2px solid #763400; outline-offset:2px; }
.photo-placeholder { display:grid; justify-items:center; gap:.3rem; color:#763400; }
.photo-placeholder svg { width:2.4rem; height:2.4rem; margin-bottom:.2rem; color:#763400; }
.photo-placeholder small { color:#a94700; font-weight:400; font-size:.86rem; }
.sample-form .photo-zone input,.sample-form .photo-camera input { position:absolute; inset:0; width:100%; height:100%; opacity:0; cursor:pointer; }
.photo-actions { display:flex; flex-wrap:wrap; gap:.55rem; }
.sample-form .photo-actions label { display:inline-flex; align-items:center; position:relative; padding:.55rem .85rem; border-radius:.55rem; background:#fff; color:#542900; border:1px solid #d39764; cursor:pointer; }
.sample-form .photo-actions .photo-camera { background:#542900; color:#fff; border-color:#542900; }
.photo-actions label:focus-within { outline:2px solid #763400; outline-offset:2px; }
.photo-actions .photo-remove { background:#fff; color:#74291e; border:1px solid #dbb5ae; }
.photo-status { margin:.65rem 0 0; font-size:.85rem; color:#763400; }
.photo-card .photo-zone .evidence { max-height:17rem; max-width:100%; margin:0; object-fit:contain; }

.concrete-start { margin:1rem 0 1.5rem; }
.concrete-start .concrete-primary { display:block; min-height:3.25rem; padding:.85rem 1.2rem; }
.concrete-choice { display:flex; flex-wrap:wrap; gap:.65rem; min-width:0; padding:.85rem; border:1px solid var(--line); border-radius:.65rem; background:#fff2e3; }
.concrete-choice legend { padding:0 .3rem; font-weight:750; }
.sample-form .concrete-choice label { display:flex; align-items:center; gap:.45rem; padding:.45rem .8rem; background:white; border:1px solid #edc9a8; border-radius:.55rem; cursor:pointer; }
.sample-form .concrete-choice input { width:1rem; height:1rem; accent-color:#763400; }
.concrete-choice label:has(:checked) { outline:2px solid #763400; }
.concrete-primary { background:#763400; color:white; padding:.7rem 1rem; border-radius:.65rem; font-weight:750; text-decoration:none; }
.sample-form .sample-switch { display:flex; align-items:center; gap:.6rem; padding:.75rem; border:1px solid var(--line); border-radius:.6rem; background:#fff2e3; }
.sample-switch input { width:1.2rem; height:1.2rem; accent-color:#763400; }
#fecha-fundida { padding:.5rem; border:1px solid #d39764; border-radius:.45rem; }
@media screen {
  :root {
    --ink:#32190c; --accent:#763400; --line:#ffe6cb;
    --surface:#fff; --canvas:#fff2e3; --muted:#763400; --gold:#ee850d;
  }
  body { background:var(--canvas); color:var(--ink); }
  .app-screen { min-height:100vh; }
  .app-screen > header { background:#fff; border-bottom:3px solid var(--gold); padding:.78rem max(1rem,calc((100vw - 88rem)/2)); }
  .site-brand { color:#542900; display:inline-flex; gap:.85rem; align-items:center; font-size:1.18rem; }
  .site-logo { width:3.15rem; height:3.15rem; border:2px solid #ffe6cb; border-radius:.7rem; }
  .app-screen > main { width:100%; max-width:76rem; margin:0 auto; padding:1.25rem clamp(1rem,3vw,2.5rem) 3.5rem; min-width:0; }
  .app-nav { background:#fff; top:0; box-shadow:0 8px 24px #32190c0b; }
  .app-nav .nav-links { width:100%; max-width:none; padding:.6rem .8rem; gap:.4rem; }
  .app-nav .nav-links a { min-height:2.65rem; display:flex; align-items:center; justify-content:center; white-space:nowrap; border:1px solid transparent; }
  .app-nav .nav-links a:hover { border-color:var(--line); color:#542900; }
  .app-nav .nav-links a[aria-current] { background:#ffe6cb; color:#542900; border-color:#edc9a8; box-shadow:none; }
  .page-heading {
    display:flex; flex-wrap:wrap; justify-content:space-between; align-items:center; gap:1rem;
    border:1px solid var(--line); background:var(--surface); border-radius:1.12rem;
    padding:clamp(1rem,2.8vw,1.8rem); margin-bottom:1.25rem;
  }
  .page-heading h1 { font-size:clamp(1.62rem,3vw,2.6rem); margin:0; color:var(--ink); line-height:1.14; letter-spacing:-.045em; }
  .dashboard-screen .page-heading {
    background:linear-gradient(125deg,#fff,#ffe6cb);
    border:0; border-bottom:4px solid var(--gold); padding:clamp(1.5rem,4vw,3rem);
    box-shadow:0 10px 30px #32190c26;
  }
  .dashboard-screen .page-heading h1 { color:#542900; font-size:clamp(2rem,4vw,3.4rem); }
  .page-heading .account { display:flex; justify-content:flex-end; gap:.65rem; margin:0; padding:0; border:0; background:transparent; }
  .account .account-identity { display:flex; flex-direction:column; gap:.1rem; font-weight:700; line-height:1.2; overflow-wrap:anywhere; }
  .account .account-identity small { color:var(--muted); font-weight:500; font-size:.79rem; }
  .dashboard-screen .account-identity { color:#542900; }
  .dashboard-screen .account-identity small { color:#763400; }
  .page-heading .account button { white-space:nowrap; min-height:2.55rem; border-radius:.6rem; }
  .dashboard-grid,.equipment-grid { gap:clamp(.8rem,2vw,1.2rem); }
  .interactive-card { padding:1rem; gap:.85rem; border-radius:1rem; box-shadow:0 8px 21px #54290010; overflow:hidden; }
  .interactive-card .card-art { height:9.2rem; border:0; border-radius:.8rem; }
  .interactive-card .card-art .equipment-icon { max-width:16rem; max-height:8.7rem; }
  .interactive-card .card-copy { padding:.1rem .25rem; }
  .interactive-card strong { font-size:clamp(1.3rem,2.6vw,1.7rem); }
  .interactive-card .card-action {
    padding:.7rem .82rem; border:0; border-radius:.65rem;
    color:var(--card-accent); background:var(--card-tint);
  }
  .interactive-card:hover .card-action { background:var(--card-accent); color:#fff; }
  .interactive-card[data-alert="true"] { border-color:#cf9790; }
  .interactive-card[data-alert="true"] .card-action { background:#fbeae8; color:#8b2f25; }
  .module:not(#informe) { background:var(--surface); padding:clamp(1rem,2.7vw,1.6rem); border-radius:1rem; box-shadow:0 6px 20px #32190c0a; }
  .module.equipment-alert:not(#informe) { background:#fff1ef; border-color:#ba4033; }
  .module h2 { font-size:clamp(1.18rem,2.4vw,1.5rem); letter-spacing:-.025em; }
  .module .sample-form,.module .check-form { gap:1.05rem; }
  .module .sample-group,.module .element-picker,.module .check-point { background:#fffaf5; border-color:#edc9a8; }
  .sample-form input:not([type=radio]):not([type=checkbox]):not([type=file]),
  .sample-form select,.sample-form textarea,.check-form select,.check-form textarea,.check-form input:not([type=hidden]) {
    min-height:2.8rem; border-color:#edc9a8; border-radius:.62rem; background:#fff; color:var(--ink);
  }
  .sample-form :is(input,select,textarea):focus-visible,.check-form :is(input,select,textarea):focus-visible {
    outline:2px solid #763400; outline-offset:2px;
  }
  .sample-form input[readonly] { background:#fff2e3 !important; }
  .photo-card { border-color:#edc9a8; border-radius:.95rem; }
  .sample-form .photo-zone { background:#fff2e3; border-color:#d39764; }
  .table-wrap { border:1px solid var(--line); border-radius:.75rem; }
  .table-wrap thead th { background:#fff2e3; color:#542900; }
  .table-wrap tbody tr:nth-child(even) { background:#fffaf5; }
  .table-wrap tbody tr:hover { background:#fff2e3; }
  .report-actions button,.concrete-primary,.login-submit { border-radius:.65rem; font-weight:750; }
  .login-screen { background:radial-gradient(ellipse at 18% 18%,#ffdfb8 0,transparent 60%),linear-gradient(140deg,#fff5e9,#fff 65%,#ffe9cf); }
  .login-screen main { width:min(100%,30rem); }
  .login-shell { border:0; border-top:4px solid var(--gold); border-radius:1.3rem; box-shadow:0 25px 65px #76340024; }
  .site-brand .site-logo, .login-brand .site-logo { width:clamp(112px,35vw,168px);height:auto;aspect-ratio:214/65;object-fit:contain;border:none;border-radius:0; }
  .login-brand .site-logo { width:min(100%,202px); }
  .site-brand,.login-brand { flex-wrap:wrap; }
  .login-brand { justify-content:center; gap:.9rem; padding:0 0 .8rem; border-bottom:1px solid var(--line); font-size:1.15rem; }
  .login-shell .login-submit { min-height:3rem; }
  @media (min-width:64rem) {
    .app-screen { display:grid; grid-template-columns:minmax(11rem,13.5rem) minmax(0,1fr); grid-template-rows:auto 1fr; }
    .app-screen > header { grid-column:1 / -1; }
    .app-screen > .app-nav { grid-column:1; grid-row:2; align-self:start; border-right:1px solid var(--line); border-bottom:0; min-height:100vh; padding:1.15rem .75rem; }
    .app-nav .nav-links { flex-direction:column; padding:0; }
    .app-nav .nav-links a { justify-content:flex-start; padding-left:1rem; }
    .app-screen > main { grid-column:2; grid-row:2; }
  }
  .inspection-table table { min-width:39rem; border-collapse:collapse; }
  .inspection-table :is(th,td) { border:1px solid #edc9a8; padding:.45rem; }
  .inspection-table :is(th,td):is(:nth-child(1),:nth-child(3),:nth-child(4),:nth-child(5)) { text-align:center; white-space:nowrap; }
  .inspection-table .inspection-group th { background:#ffe6cb; text-align:left; }
  .inspection-table tbody th[scope=row] { width:36%; text-align:left; font-weight:650; }
  .inspection-table td:last-child { min-width:9rem; }
  .check-form .inspection-table input[type=radio] { width:1.15rem; height:1.15rem; min-height:0; accent-color:#763400; }
  .check-form .inspection-table textarea { min-height:2.05rem; }
  .check-form .inspection-table .inspection-pending { display:flex; flex-direction:row; align-items:center; font-size:.75rem; font-weight:500; margin-top:.25rem; }
  @media (max-width:42rem) {
    .app-nav .nav-links { flex-wrap:nowrap; overflow-x:auto; padding:.38rem .55rem; }
    .app-nav .nav-links a { padding:.4rem .6rem; }
    .page-heading .account { justify-content:space-between; width:100%; }
    .interactive-card .card-art { height:7.3rem; }
    .interactive-card .card-art .equipment-icon { max-height:7rem; }
    .module .table-wrap { max-width:100%; }
  }
  @media (prefers-reduced-motion:reduce) { .interactive-card,.interactive-card .card-art > * { transition:none; } }
}
@media print {
  body:has(#informe) .page-heading { display:none; }
}

.work-shortcuts a { display:inline-block; padding:.55rem .8rem; border-radius:.65rem; background:#ffe6cb; color:#542900; font-weight:750; text-decoration:none; }
.work-gantt-wrap { overflow:auto; margin-top:.85rem; }
.work-gantt { min-width:660px; }
.gantt-row { display:grid; grid-template-columns:12rem minmax(0,1fr); align-items:center; gap:1.3rem; padding:.5rem 2.6rem .5rem .3rem; border-bottom:1px solid var(--line); }
.gantt-row small { display:block; color:#763400; }
.gantt-axis,.gantt-track { position:relative; }
.gantt-axis { height:1.3rem; }
.gantt-axis span { position:absolute; font-size:.73rem; transform:translateX(-50%); white-space:nowrap; }
.gantt-track { height:2rem; border-radius:.25rem; background:repeating-linear-gradient(90deg,#fff2e3 0,#fff2e3 calc(25% - 1px),#edc9a8 25%); }
.gantt-bar { position:absolute; min-width:3px; height:.45rem; border-radius:.3rem; }
.gantt-bar.planned { top:.35rem; background:#763400; }
.gantt-bar.actual { top:1.15rem; background:#ee850d; }
.gantt-legend { display:flex; flex-wrap:wrap; gap:.8rem; font-size:.87rem; }
.gantt-legend span:before { content:""; display:inline-block; width:.72rem; height:.72rem; border-radius:.15rem; margin-right:.35rem; }
.gantt-legend .planned:before { background:#763400; }
.gantt-legend .actual:before { background:#ee850d; }
.sample-form .work-check { display:flex; align-items:center; gap:.55rem; margin:.45rem 0; }
.sample-form .work-check input { width:1rem; min-height:1rem; accent-color:#763400; }
.work-list { padding-left:1.25rem; }
.work-list li { padding:.2rem 0; }

.mix-photo-zone { padding:1rem; border:1px dashed #d39764; background:#fff2e3; border-radius:.85rem; }
.mix-photo-controls { display:flex; flex-wrap:wrap; gap:.65rem; }
.mix-photo-button { position:relative; display:inline-flex; align-items:center; min-height:2.75rem; padding:.5rem .9rem; border-radius:.6rem; background:#542900; color:white; font-weight:700; cursor:pointer; }
.mix-photo-button.secondary { background:white; color:#542900; border:1px solid #d39764; }
.mix-photo-button input { position:absolute; inset:0; width:100%; height:100%; opacity:0; cursor:pointer; }
.mix-photo-button:focus-within { outline:2px solid #763400; outline-offset:2px; }
#mix-photo-preview { max-height:15rem; margin-top:.8rem; object-fit:contain; }
#mix-photo-status { margin:.65rem 0 0; }
.lab-signature { min-width:0; padding:.7rem; border:1px solid var(--line); border-radius:.6rem; }
.lab-signature canvas { display:block; width:min(100%, 37.5rem); height:auto; margin:.5rem 0;
  border:1px dashed #a94700; border-radius:.4rem; background:#fff; touch-action:none; cursor:crosshair; }
.lab-signature p { margin:.2rem 0; }
.sample-form .correction-fields label:has(input[type=checkbox]) { display:flex; align-items:center; }
.sample-form .correction-fields input[type=checkbox] { width:1.15rem; min-height:0; accent-color:var(--accent); }
.concrete-screen td.is-met { background:#e5f5e9; color:#14532d; font-weight:750; }
.concrete-screen td.is-low,.strength-alert { background:#fde9e7; color:#9a2721; font-weight:750; }
#strength-form td input { min-width:5rem; }
.concrete-hub .card-copy strong { overflow-wrap:anywhere; }
.concrete-hub .card-art { background:linear-gradient(135deg,#fff0d9,#fff8ee); }
.concrete-hub .service-art { width:100%; height:100%; max-width:17rem; min-height:0; }
.concrete-hub .card-action::after { content:"→"; float:right; }
@media (prefers-reduced-motion:no-preference) {
  .concrete-hub .interactive-card, .concrete-hub .service-art, .concrete-hub .service-detail,
  .concrete-hub .card-action::after { transition:transform .14s ease-out; }
  .concrete-hub a:is(:hover,:focus-visible) .service-detail { transform:translateY(-3px); }
  .concrete-hub a:is(:hover,:focus-visible) .card-action::after { transform:translateX(4px); }
  .concrete-hub a:active .service-art { transform:scale(.96); }
}
.strength-chart { display:block; width:min(100%, 720px); height:auto; }
#informe.sample-report { max-width:54rem; margin-inline:auto; }
#informe.sample-report .report-heading { display:flex; flex-wrap:wrap; align-items:center; justify-content:space-between; gap:.5rem; }
#informe.sample-report :is(h2,h3,p,figure) { margin:.15em 0; }
#informe.sample-report .report-summary { grid-template-columns:repeat(2,1fr); margin:.55rem 0; padding:.45rem .65rem; }
#informe.sample-report .report-summary:has(.foundation) { grid-template-columns:auto 1fr 1fr; align-items:center; }
.foundation { width:3.8em; height:3.5em; color:#d45a08; }
#informe.sample-report dl { display:grid; grid-template-columns:repeat(auto-fit,minmax(9rem,1fr)); gap:.3rem .6rem; margin:.45rem 0; }
#informe.sample-report dl > div { min-width:0; overflow-wrap:anywhere; padding:.2rem 0; border-bottom:1px solid var(--report-line); }
#informe.sample-report .sample-report-concept { border-top:1px solid var(--report-line); padding-top:.35rem; overflow-wrap:anywhere; }
.sample-report-photos { --photo-height:16rem; display:grid; grid-template-columns:repeat(auto-fit,minmax(min(100%,12rem),1fr)); gap:.45rem; text-align:center; margin-top:.4rem; }
.sample-report-photos figure { min-width:0; }
.sample-report-photos img { display:block; width:100%; height:var(--photo-height); object-fit:contain; background:#fff6ec; }
.sample-report-photos figcaption { font-size:.8em; }
.sample-report-signature { width:max-content; max-width:100%; margin:.45rem 0 0; font-size:.88em; break-inside:avoid; }
.sample-report-signature .report-signature-image { display:block; width:6.4rem; height:1.7rem; object-fit:contain; mix-blend-mode:multiply; }
.sample-report-signature .report-signature-line { border-top:1px solid var(--report-line); min-width:10rem; padding:.12rem 0; font-size:.85em; }
.sample-report-signature p:first-of-type { font-weight:700; }
#informe.sample-report.measure-print { width:190mm; max-width:none; }
#informe.sample-report.measure-print, #informe.sample-report.measure-print * { box-sizing:border-box; }
@media print {
  body:has(.sample-report) main { max-width:none; margin:0; }
  body:has(.sample-report) :is(nav,.page-heading,.report-actions) { display:none; }
  #informe.sample-report { width:190mm; max-width:none; zoom:var(--sample-print-scale,1); margin:0 auto; }
}
#informe.sample-report.measure-print { padding:2.5mm; font:9pt/1.2 system-ui,sans-serif; }
#informe.sample-report.measure-print .report-heading { padding:2mm 3mm; }
#informe.sample-report.measure-print .sample-report-photos { --photo-height:42mm; grid-template-columns:none; grid-auto-flow:column; grid-auto-columns:1fr; }
@media print {
  #informe.sample-report { padding:2.5mm; font:9pt/1.2 system-ui,sans-serif; }
  #informe.sample-report .report-heading { padding:2mm 3mm; }
  #informe.sample-report .sample-report-photos { --photo-height:42mm; grid-template-columns:none; grid-auto-flow:column; grid-auto-columns:1fr; }
}
@media print {
  #informe.sample-report { break-inside:avoid; }
}
.inspection-table .answer span {display:none}
.inspection-table .answer {display:flex;align-items:center;justify-content:center;cursor:pointer}
.inspection-table textarea:required {border:2px solid #a94700}
@media screen and (max-width:42rem) {
 #equipment-inspection .inspection-meta,#equipment-inspection .signature-block {grid-template-columns:minmax(0,1fr)}
 .check-form,.inspection-table,.inspection-table table,.inspection-table tbody {min-width:0;width:100%;max-width:100%}
 .inspection-table table,.inspection-table tbody {display:block}
 .inspection-table thead,.inspection-table colgroup {display:none}
 .inspection-table tr {display:grid;grid-template-columns:repeat(3,minmax(0,1fr));border:1px solid #edc9a8;border-radius:12px;margin:0 0 .65rem;overflow:hidden}
 .inspection-table tr>td,.inspection-table tr>th {border:0;padding:.28rem;min-width:0}
 .inspection-table tbody tr th[scope=row],.inspection-table .inspection-group th,.inspection-table tr td:last-child {grid-column:1/-1;white-space:normal;overflow-wrap:anywhere;width:auto;min-width:0;padding:.6rem;text-align:left}
 .inspection-table tr td:first-child {grid-column:1/-1;text-align:left;background:#fff2e3;font-weight:bold;color:#843700}
 .inspection-table tr td:first-child:before {content:"Punto "}
 .inspection-table .answer span {display:inline}
 .inspection-table tr td .answer {display:flex;flex-direction:column;justify-content:center;align-items:center;gap:.25rem;min-height:3.8rem;font-size:.82rem;border:1px solid #edc9a8;border-radius:.55rem}
 .inspection-table .answer:has(:checked) {background:#fff0de;outline:2px solid #b75300}
 .inspection-table textarea {width:100%;font-size:16px}
 .inspection-table .inspection-pending {min-height:2.5rem}
}

"""


MODULE_ART = {
    "sst": '<rect x="35" y="9" width="69" height="74" rx="8" fill="#445867"/><rect x="41" y="16" width="57" height="61" rx="4" fill="white"/><rect x="55" y="5" width="29" height="14" rx="4" fill="#ed811e"/><path d="M51 34l5 5 9-10M51 53l5 5 9-10M73 35h17M73 53h17" fill="none" stroke="#bc5000" stroke-width="4"/>',

    "concreto": '<path fill="#763400" d="M31 65 44 32h30l13 33z"/><path fill="#542900" d="M26 65h65v8H26zM45 26h27v7H45z"/><path fill="#d89a3d" d="m102 70 18-49 5 2-18 49z"/><path fill="#a94700" d="M92 72h39v5H92z"/>',
    "equipos": '<path fill="#a94700" d="M24 66h10l8-29h39l13 27h16l13 10H25z"/><path fill="#edc9a8" d="m47 43-5 19h38l-8-19z"/><path fill="#e2a64b" d="m75 62 43 4 23-13-9 24h-26z"/><circle fill="#542900" cx="46" cy="73" r="12"/><circle fill="#542900" cx="84" cy="73" r="12"/>',
    "obra": '<path fill="#b96d3c" d="M26 74h104v8H26zM40 38h54v36H40z"/><path fill="#dba458" d="M90 24h27v50H90zM38 33h57v7H38z"/><path fill="#fff0ce" d="M48 47h12v10H48zm19 0h12v10H67zm-19 15h12v10H48zm19 0h12v10H67zm30-30h12v9H97zm0 15h12v9H97zm0 15h12v9H97z"/><path fill="#844828" d="M101 15h5v13h-5z"/>',
}


def module_art(key):
    if key == EQUIPMENT_HUB[1:]:
        return equipment_icon("minicargador")
    if key == "equipos":
        return equipment_icon("domat")
    if key == "herramientas":
        return equipment_icon(HAND)
    return '<svg class="equipment-icon" viewBox="0 0 160 88" aria-hidden="true" focusable="false">' + MODULE_ART[key] + '</svg>'


def allowed_modules(username):
    role = role_of(username)
    if role == "sst" and username != "sst":
        return frozenset()
    if role == "equipos":
        with connect(DATABASE) as db:
            row = db.execute("SELECT machine FROM users WHERE username=?", (username,)).fetchone()
        if row and row[0] in HAND_CATALOG:
            return frozenset({"/herramientas", EQUIPMENT_HUB})
    return MODULE_ACCESS[role]


def app_navigation(username, token, path):
    destinations = [("/", "Inicio")]
    allowed = allowed_modules(username)
    destinations.extend(
        (route, label) for route, (label, _) in MODULES.items()
        if route in allowed and route not in EQUIPMENT_SECTIONS
    )
    if username == ADMIN_USERNAME:
        destinations.append(("/usuarios", "Usuarios"))
    links = []
    for route, label in destinations:
        marker = ' aria-current="page"' if path == route else (
            ' aria-current="location"' if route != "/" and path.startswith(route + "/") else ""
        )
        links.append(f'<a href="{route}"{marker}>{label}</a>')
    return f"""
<nav class="app-nav" aria-label="Navegación principal"><div class="nav-links">{''.join(links)}</div></nav>
""", f"""
<div class="account">
<span class="account-identity">{escape(username)}<small>{ROLES[role_of(username)]}</small></span>
<form method="post" action="/salir">
<input type="hidden" name="sesion" value="{escape(token, quote=True)}">
<button type="submit">Cerrar sesión</button>
</form>
</div>

"""


FAVICON_PNG = b64decode("iVBORw0KGgoAAAANSUhEUgAAAEAAAABACAMAAACdt4HsAAABQVBMVEX///+7zMx3iJlEVXciRGYzRGZEZnd3iKrM3d3d7u4iM1URM1WImaqqqrsAEUQAETMzVXfd3e4AIkSImZnu7u4AIlURIkRVZoi7u8wzVWYAADOIiJlmd4jd3d2ZqqqZmarMzN2qu7sRM0SZqrtmd5ndzKru3aqZmbtVZnfMqmbdu1UAACIiM2bMu3fu7v9EVWbdzHfMqkT//93d3bv/7szdu2bu7t3u7rvMzKru3bvMqjP/7t3/7rv//+7u7sz/3ardqlXd3Znu3ZmqqqrdzIjMmSLu3Yi7u6rdzJm7u7vuzJndqkTdu3fuzIgAIjP//8z/3Yj/3ZkRIjPMzMyIiGYzRFUiRFXdqiJ3d3dmd3eZmZm7zN3Mu4iqqpnMmRHMiABERGZ3d4h3iIgAABFmZncAESJVVXciM0RVZmbu//9VVWaR5mr5AAAEIUlEQVRYw+1VbVfiRhidDIRCIMyGzIZgZgjBLU1Na9SiiIjbKlp1u7Qlja3b16hsVv//D+gzQV3QJeyXnu4H7zkhk8zcO5M7zx0QesITPlVIOJPNyrnP8ggVlOI9splS4WPoarY8ASk/y2uiUZkA3lT0hXSaIUB4PqEQQ5owy3c6pLqArykkGQdICKaQkmuyDFdFdC2V0udXysnEOWwxGVZsJAL0trMqFAyaJpCBIeVKaTKGA0GaEph0k3oK3xZ8o3H/7DTNGYFlIcBSBMQHlKWpFzwx8V7AIek2qo8n0GYEmBjwYr5AYhKfL6AmDpvzBbLlSllGDwXKzz9vfYEBNaFP5Pl8CoYR95FApfjliuyJykh2OJ8i8IFKAwHy1dcr/K6+ZD6fj1aLMKT2QKBMfL62vvHNs2QDJJQKWZg0Gzhu6O325vpWpwMOP1R/BCxmsWY/a7vd3drc6XU7u9BL/HSBfJKfaZf6rd3u3t7mTqfd2ntZKj/y+CFcUcrF9z51W53WXqv97U6/2/tub/8AXMSpAjxJv3Gb2P6g22n19tvdlUPUa20Mto6+LxKSHuflyW4VXZflu4ONVqs/6B/3Vw77sJjeoHe0nSVEXegjKHjyydoprKC/hlpd9AoE0Gmn9wN9fZxZGqbvZV2UXNP58acN9LqNjrfotlZYP9yiq+gU9Y7Qz/uuN8qnKtBqDueDX6wXfnhmVOBk9cJXv/62NKwocvX8ze9/7C4rRW0+XXN0lpOblaJyVsu5jIkQ1XcO/6zmamfNJA+Gi/E8I22W8TPVkZehs+fezl/t210qEh/7itK0Psin9UAQ5aUHe90//Ltz21Q8QaVmypmAJOKFswvor232Ji2TeP+gRTAZjuZlVoU+ulDh/wE2iC8210/OZJMiA8qNN6f2+6Qm1+Zbd3EZOaHEObdV5ASUXBXIQUApowWVI64F4Inu4ZBQqlLOkcaRwxF1GvcCSczpaOz6jBluRIZ20xj7jWHjrUwkn4wIRyWCbE9VQj8aofDqbdg05fjdHZ8m/ybX8KuAQAkZOhqrJnEIVy8I9t3rcR2VvKGnuyM8tuIojghu3vjx+1y6nsqvpKGKFFfTvbrCEAkaRDVKcGEZnmykE9Vz2MjRKbu8cTy7JDWYd58q6nvjODCWUciiWNEsT28GjaFjOLFvYDB2WBefwIZSGIeIX9rIj2PnJp4uOPAFwXkMIeDwloswUKQhCi0qGqJH3IJrHo6g2YDx6am+Xdp0kya/kn+STrFWAwgEBf1Cgx7AjVMOc1nndTWPqKqb6VMiijGzLJtZrsUi3b5wLVfXMecRpP1CtWxroUCE+QVW2TmzLX5luSByogPryjGjRmi+wScLBBDnVJPeRdeqxmleow6FsoNZNRt8C0TvR1iHqPSphvYJT/jP8C/6O47onDjAswAAAABJRU5ErkJggg==")


def loconstruimos_logo(css_class):
    return f'<img class="{css_class}" src="{BRAND_URL}" alt="Loconstruimos.co">'


def page(title, content, navigation="", account="", login=False, concrete=False):
    logo = loconstruimos_logo("site-logo")
    brand = logo + "<span>Gestión de Obra</span>"
    header = f'<header><a class="site-brand" href="/">{brand}</a></header>'
    heading = f"<h1>{title}</h1>"
    body_class = "login-screen" if login else "app-screen dashboard-screen" if title == "Panel de trabajo" else "app-screen"
    if concrete:
        body_class += " concrete-screen"
    if login:
        header = ""
        panel = f'<div class="login-shell"><div class="login-brand">{brand}</div>{heading}{content}</div>'
    else:
        panel = f'<div class="page-heading">{heading}{account}</div>{content}'
    return f"""<!doctype html>
<html lang="es">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} | Gestión de Obra</title>
<link rel="icon" type="image/png" sizes="64x64" href="/favicon.png">
<link rel="stylesheet" href="{STYLE_URL}">
</head>
<body class="{body_class}">
{header}{navigation}
<main>{panel}</main>
</body>
</html>"""


PHOTO_PREFIX = "data:image/jpeg;base64,"















COLUMN_LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
COLUMN_CODES = {n: tuple(f"{n}{letter}" for letter in COLUMN_LETTERS) for n in range(1,100)}
COLUMN_ORDER = {code: (n,code[-1]) for n,codes in COLUMN_CODES.items() for code in codes}


def column_codes(raw, strict=False):
    codes=set()
    for token in raw.split(","):
        code=token.strip().upper()
        if not code:
            continue
        if fullmatch(r"[A-Z][1-9][0-9]?",code):
            code=code[1:]+code[0]
        if code in COLUMN_ORDER:
            codes.add(code)
        elif strict:
            raise ValueError("Selecciona columnas válidas de la lista.")
    return sorted(codes,key=COLUMN_ORDER.get)


















def select_options(name, options, selected="", blank="Seleccionar"):
    items = "".join(
        f'<option value="{escape(value, quote=True)}"{" selected" if value == selected else ""}>{escape(label)}</option>'
        for value, label in options
    )
    return f'<select name="{name}"><option value="">{escape(blank)}</option>{items}</select>'








RESULT_COLORS = {"ok": "#08723d", "alert": "#bb1024", "pending": "#394354"}


def result_state(classification):
    return {"Dentro del intervalo": "ok", "Fuera del intervalo": "alert"}.get(classification, "pending")


def color_for_result(status):
    rgb = bytes.fromhex(RESULT_COLORS[result_state(status)][1:])
    return " ".join(f"{channel/255:.4f}" for channel in rgb)






















CONCRETE_ELEMENTS = {
    "viga": ("Viga", "M12 30h50v13H12zm7-3h36v3H19z"),
    "columna": ("Columna", "M26 8h20v43H26zm-7 43h34v5H19z"),
    "columna_pantalla": ("Columna y pantalla", "M7 10L16 6L26 10V14L58 7L65 11V50L26 58L17 62L7 58Z"),
    "placa": ("Placa o losa", "M6 38l31-20 29 12-33 21zM6 40l27 13 33-21v5L33 58 6 45z"),
    "zapata": ("Zapata", "M27 11h18v21H27zM20 32h32l12 15H8zm-12 17h56v7H8z"),
    "cimentacion": ("Cimentación", "M17 4H32V24H69V36H32V42H40L47 52V62H2V52L9 42H17Z"),
    "pantalla": ("Pantalla", "M6 14h60v40H6zM3 10h8v48H3zm58 0h8v48h-8z"),
    "muro": ("Muro", "M12 18l42-8v45l-42 8zM56 11l7 5v43l-7-4z"),
    "pilote": ("Pilote", "M27 15h18v32l-9 12-9-12zm0-4c0-5 18-5 18 0s-18 5-18 0z"),
    "escalera": ("Escalera", "M8 49h13V37h14V26h14V15h15v15L27 57H8z"),
    "otro": ("Otro", "M13 20h46v34H13zm5-6h36v4H18z"),
}














# Field labels describe what the operator saw; the report renders the corresponding technical terminology.




































def checked_photo(data):
    if data and (not data.startswith(PHOTO_PREFIX) or pdf_jpeg(data) is None):
        raise ValueError("Selecciona una fotografía JPEG válida.")
    return data






















def concrete_today():
    return datetime.now(timezone(timedelta(hours=-5))).date().isoformat()


def valid_fundida_day(value):
    try:
        return date.fromisoformat(value).isoformat() == value
    except ValueError:
        return False




STRENGTH_AGES = (1, 3, 7, 14, 28, 56)









































































































FUNDIDA_ENGINEER = "Cristhian Fernando Reyes Florez"
FUNDIDA_ENGINEER_ROLE = "Ingeniero de producción y control de Calidad"
FUNDIDA_ENGINEER_LICENSE = "161037-0686953 TLM"
REPORT_SIGNER_LINES = (
    FUNDIDA_ENGINEER,
    FUNDIDA_ENGINEER_ROLE,
    f"T.P. {FUNDIDA_ENGINEER_LICENSE}",
    "Lo construimos.co",
)


def admin_report_signature(username):
    encoded = environ.get("OBRA_ADMIN_SIGNATURE_JPEG", "") if username == ADMIN_USERNAME else ""
    photo = PHOTO_PREFIX + encoded if encoded else ""
    return photo if photo and pdf_jpeg(photo) else ""
















CLAIM_TITLE = "Informe Técnico de Reclamación en Calidad"















def pdf_jpeg(photo):
    # Read JPEG frame dimensions and color channels for direct PDF embedding.
    try:
        data = b64decode(photo[len(PHOTO_PREFIX):], validate=True)
    except ValueError:
        return None
    if not data.startswith(b"\xff\xd8"):
        return None
    offset = 2
    frames = {0xC0, 0xC1, 0xC2}
    while offset + 4 <= len(data) and data[offset] == 0xFF:
        marker = data[offset + 1]
        if marker == 0xFF:
            offset += 1
            continue
        size = int.from_bytes(data[offset + 2:offset + 4], "big")
        if size < 2 or offset + 2 + size > len(data):
            return None
        if marker in frames and size >= 8:
            height = int.from_bytes(data[offset + 5:offset + 7], "big")
            width = int.from_bytes(data[offset + 7:offset + 9], "big")
            channels = data[offset + 9]
            if width and height and data[offset + 4] == 8 and channels in (1, 3):
                return data, width, height, channels
            return None
        if marker == 0xDA:
            return None
        offset += size + 2
    return None




def users_page(accounts, token, saved=False, error="", updated=False):
    feedback = (
        f'<p class="error" role="alert">{escape(error)}</p>' if error else
        '<p role="status">Usuario creado correctamente.</p>' if saved else '<p role="status">Cambios guardados.</p>' if updated else ""
    )
    names = [u for u in accounts.usernames() if role_of(u)!="concreto"]
    with connect(accounts.database) as db:
        inactive = {x[0] for x in db.execute("SELECT username FROM users WHERE password_hash=?",(bytes(32),))}
    machines = {u: accounts.assigned_machine(u) for u in accounts.usernames()}
    rows = "".join(
        f'<tr><td>{escape(u)}{" · Pendiente de contraseña" if u in inactive else ""}</td><td>{ROLES[role_of(u)]}</td><td>{escape(EQUIPMENT[machines[u]][0]) if machines[u] else "—"}</td></tr>' for u in names
    )

    access_options = "".join(f'<option value="{escape(u)}" data-area="{role_of(u)}" data-machine="{machines[u]}">{escape(u)} · {ROLES[role_of(u)]}</option>' for u in names if u != ADMIN_USERNAME)
    areas = '<label>Área de trabajo<select name="area" required><option value="obra">Actividades de Obra</option><option value="equipos">Herramienta y equipos</option><option value="sst">Coordinadora SST · Solo consulta</option></select></label>'
    areas += '<label data-equipo>Equipo u oficio asignado' + select_options("equipo", ((k,v[0]) for k,v in EQUIPMENT.items())) + '</label>'

    return f"""
<a class="back" href="/">Volver al inicio</a>
<section class="module"><h2>Accesos por área</h2>
{feedback}
<p>Para activar las cuentas equipos, obra y sst, asigna una contraseña a cada una. Para reasignar personal, selecciona la cuenta y cambia el área. Deja la contraseña vacía para conservarla.</p>
<form action="/usuarios" method="post" class="sample-form" id="areas">
<input type="hidden" name="sesion" value="{escape(token,quote=True)}"><input type="hidden" name="accion" value="area">
<label>Cuenta<select name="usuario" required>{access_options}</select></label>{areas}
<label>Nueva contraseña<input type="password" name="contrasena" minlength="8" maxlength="128" autocomplete="new-password"></label>
<button>Guardar acceso</button></form>
<p>Crea una cuenta por operario y selecciona una máquina o un oficio en Herramienta y equipos. Al reasignarla se cerrará la sesión del operario.</p>
<script>
document.addEventListener('DOMContentLoaded',()=>{{
 for(const form of document.querySelectorAll('#areas,#create-lab-user')){{
  const f=form.elements;
  function sync(){{

   const active=f.area.value==='equipos';
   f.equipo.disabled=!active;
   f.equipo.required=active;
   f.equipo.closest('label').style.display=active?'':'none';
  }}
  f.area.addEventListener('change',sync);
  if(form.id==='create-lab-user') f.area.querySelector('[value=sst]').remove();
  if(form.id==='areas'){{
   const load=()=>{{
    const option=f.usuario.selectedOptions[0];
    for(const choice of f.area.options){{
     choice.hidden=choice.disabled=(choice.value==='sst')!==(option.value==='sst');
    }}
    f.area.value=option.dataset.area;
    f.equipo.value=option.dataset.machine;
    sync();
   }};
   f.usuario.addEventListener('change',load);
   load();
  }}
  sync();
 }}
}});
</script>
</section><section class="module"><h2>Crear usuario operativo</h2>
<form id="create-lab-user" class="sample-form" action="/usuarios" method="post">
<input type="hidden" name="sesion" value="{escape(token, quote=True)}">
{areas}<label>Usuario<input name="usuario" minlength="3" maxlength="40" autocomplete="off" required></label>
<label>Contraseña<input type="password" name="contrasena" minlength="8" maxlength="128" autocomplete="new-password" required></label>

<div class="wide"><button type="submit">Crear usuario</button></div>
</form></section>

<section class="module"><h2>Usuarios registrados</h2>
<div class="table-wrap"><table><thead><tr><th>Usuario</th><th>Perfil</th><th>Cargo o equipo asignado</th></tr></thead>
<tbody>{rows}</tbody></table></div></section>
"""
ADMIN_INSPECTION_JOB = "Ing de producción y control de calidad del concreto"
INSPECTION_TITLE = "Checklist preoperacional"
# ! identifies safety-related points; ? identifies configuration-dependent points.
EQUIPMENT = {
    "domat": ("Planta mezcladora Domat de 1 m³", (
        ("Inspección preoperacional", (
            "!Bastidor, apoyos, escaleras y barandas",
            "!Paradas de emergencia, guardas y enclavamientos",
            "!Tablero eléctrico, cableado y puesta a tierra visibles",
            "Tolvas de arena y grava, compuertas y uniones",
            "!Banda de agregados, rodillos, accionamiento y guardas",
            "Báscula de agregados, celdas de carga e indicación en Dosimat",
            "?!Silo o tolva de cemento, filtro y conexiones visibles",
            "?!Tornillo sinfín de cemento, motorreductor y guardas",
            "Báscula o sistema de dosificación de cemento",
            "Bomba de agua, tuberías, válvulas y medidor de dosificación",
            "?Depósitos, bombas y líneas de dosificación de aditivos",
            "?!Compresor, regulador, mangueras y actuadores neumáticos",
            "?!Unidad hidráulica, mangueras y cilindros",
            "!Mezclador de 1 m³: tapas, guardas y motorreductor",
            "!Compuerta y canaleta de descarga del mezclador",
        )),
    )),
    "minicargador": ("Mini Cargador Caterpillar", (
        ("Motor y refrigeración", (
            "Motor diésel", "Varilla de aceite", "Filtro de aceite", "Filtro de combustible",
            "Separador de agua", "Tanque de combustible", "!Manguera de combustible", "Tapa de combustible",
            "Filtro de aire", "Radiador", "Ventilador", "Correa del ventilador", "Mangueras de refrigeración",
            "Depósito de refrigerante", "Silenciador", "?Protector térmico del escape",
        )),
        ("Hidráulica y traslación", (
            "Depósito hidráulico", "Filtro hidráulico", "!Bomba hidráulica", "!Válvula de control",
            "!Mangueras hidráulicas", "!Racores hidráulicos", "!Cilindros de levante",
            "!Vástagos de levante", "!Cilindros de inclinación", "!Vástagos de inclinación",
            "?!Acople hidráulico auxiliar", "!Motores de traslación", "?!Cadena de transmisión",
            "?!Ejes de rueda", "?!Cubos", "?!Neumáticos", "?!Llantas", "?!Tuercas de rueda",
            "?!Orugas", "?!Rodillos de oruga", "?!Tensor de oruga", "!Freno de estacionamiento",
        )),
        ("Bastidor e implemento", (
            "!Bastidor", "!Brazos de levante", "!Pasadores de brazos", "!Bujes de brazos",
            "!Retenedores de pasadores", "!Placa de acople rápido", "!Pasadores de bloqueo del implemento",
            "?!Actuador del acople rápido", "?!Cucharón", "?Cuchilla del cucharón", "?Dientes del cucharón",
            "!Puntal de soporte de brazos", "!Peldaños", "!Asideros",
        )),
        ("Cabina, mandos y eléctrico", (
            "!Estructura ROPS/FOPS", "!Asiento y fijación", "!Cinturón", "!Hebilla", "!Barra de seguridad",
            "!Sensor de asiento", "!Joysticks", "?!Pedales", "?!Puerta de cabina", "?!Salida de emergencia",
            "Batería", "Bornes de batería", "Alternador", "Motor de arranque", "Fusibles", "Tablero de instrumentos",
            "!Bocina", "!Alarma de retroceso", "!Faros", "?!Espejos", "?!Cámara de retroceso",
        )),
    )),
    "torre-grua": ("Torre Grúa", (
        ("Estructura, base y accesos", (
            "!Bastidor de base", "!Pernos de anclaje", "!Tuercas de anclaje", "!Tramos del mástil",
            "!Pernos de unión del mástil", "!Pasadores de unión", "!Seguros de pasadores", "?!Arriostres",
            "!Pluma", "!Contrapluma", "?!Tirantes", "!Contrapesos", "!Fijaciones de contrapesos",
            "!Escalera de mástil", "!Plataformas", "!Barandas",
        )),
        ("Izaje, giro y carro", (
            "!Cable de izaje", "!Terminal del cable", "!Tambor de izaje", "!Poleas de izaje",
            "!Guardacables", "!Motor de izaje", "!Reductor de izaje", "!Freno de izaje",
            "!Bloque de gancho", "!Gancho", "!Pestillo del gancho", "!Corona de giro",
            "!Piñón de giro", "!Motor de giro", "!Reductor de giro", "!Freno de giro",
            "?!Carro de pluma", "?!Ruedas del carro", "?!Cable de carro", "?!Tambor de carro",
            "?!Motor de carro", "?!Topes de carro", "?!Cabrestante de variación de pluma",
        )),
        ("Mandos, eléctrico y limitadores", (
            "?!Cabina del operador", "!Palancas de mando", "!Parada de emergencia", "!Tablero eléctrico",
            "!Cable de alimentación", "!Conductor de tierra", "?!Colector giratorio",
            "!Limitador de carga", "!Limitador de momento", "!Final de carrera superior de izaje",
            "!Final de carrera inferior de izaje", "?!Finales de carrera del carro",
            "?!Indicador de radio", "?!Indicador de ángulo de pluma", "?!Control anticolisión",
            "!Anemómetro", "!Alarma sonora", "?!Radio de comunicación", "!Placa de capacidades",
        )),
    )),
    "bomba": ("Bomba Estacionaria", (
        ("Chasis, motor y alimentación", (
            "!Bastidor", "?!Patas de apoyo", "?!Enganche de remolque", "?!Eje de remolque", "?!Ruedas de transporte",
            "?Motor diésel", "?Tanque de combustible", "?!Líneas de combustible", "?Filtro de combustible",
            "?Filtro de aire", "?Radiador", "?Ventilador", "?Batería", "?Alternador",
            "?!Motor eléctrico", "?!Cable de alimentación", "?!Conductor de tierra",
        )),
        ("Tolva y piezas de bombeo", (
            "Tolva de recepción", "!Rejilla de tolva", "!Interruptor de rejilla", "!Eje agitador",
            "Paletas del agitador", "Motor del agitador", "Bujes y sellos del agitador",
            "?!Válvula S de transferencia", "?!Cilindro de cambio de válvula", "?Placa de desgaste",
            "?Anillo de corte", "?Anillo de empuje", "?Pistones de concreto",
            "?!Cilindros de transporte de concreto", "?!Cilindros hidráulicos de accionamiento",
            "?Caja de agua", "?Depósito de lubricación", "?Bomba de engrase",
        )),
        ("Hidráulica, mandos y protecciones", (
            "Depósito hidráulico", "Filtro hidráulico", "!Bomba hidráulica principal",
            "?!Acumulador hidráulico", "!Mangueras hidráulicas", "!Racores hidráulicos", "Enfriador de aceite",
            "!Manómetro de presión", "!Bloque de válvulas hidráulicas", "!Tablero de mando", "?!Control remoto",
            "!Pulsador de parada de emergencia", "!Guardas exteriores", "!Alarma sonora",
        )),
        ("Línea de concreto", (
            "!Boca de salida", "!Reductor de salida", "!Tramos rectos de tubería", "!Codos de tubería",
            "!Manguera de impulsión", "!Manguera terminal", "!Abrazaderas", "!Juntas de unión",
            "!Pasadores de seguridad", "!Soportes de línea", "!Anclajes de línea",
        )),
    )),
}

LEGACY_EQUIPMENT = EQUIPMENT.copy()

# Formatos de obra v01. Los puntos con ! generan alerta inmediata ante un No.
EQUIPMENT.update({'minicargador': ('Minicargador',
                  [('ESTRUCTURA', ['CHASIS', 'TREN DELANTERO', 'TREN TRASERO']),
                   ('EXTINTOR', ['LATA', 'PINTURA', 'LIMPIEZA']),
                   ('FRENO', ['!MANGUERA DE FRENO', '!FUGA DE LIQUIDO DE FRENO', '!POTENCIA AL FRENADO']),
                   ('MARCHA', ['HACIA ATRÁS', 'LLANTAS']),
                   ('LUCES', ['FRONTALES', 'TRASERA', 'STOP']),
                   ('CABINA',
                    ['INDICADORES DE MOTOR',
                     'HOROMETRO',
                     '!PITO',
                     '!PITO DE REVERSA',
                     '!CINTURON DE SEGURIDAD',
                     '!PEDALES',
                     'MANOS MANUALES',
                     'EXTINTOR',
                     'ASIENTO',
                     'ESPEJO CENTRAL',
                     'ESPEJOS LATERALES',
                     'BOTIQUIN']),
                   ('SISTEMA ELECTRICO',
                    ['BATERIA',
                     'CABLES DE BATERIA',
                     'GABINETE O PORTA FUSIBLES',
                     'CABLES INSTALACIONES',
                     'LLAVE',
                     'ARRANQUE',
                     'ALTERNADOR']),
                   ('TANQUE DE COMBUSTIBLE', ['SOPORTE', 'MEDIDOR', 'TAPA', 'FUGAS DE COMBUSTIBLE']),
                   ('MOTOR',
                    ['APAGADOR',
                     'MECANISMO DE ACELRADOR',
                     'REJILLA DE VENTILADOR',
                     'CORREA DE VENTILADOR',
                     'SOPORTES DE MOTOR',
                     'EXHOSTO',
                     'FUGAS DE ACEITE O COMBUST.']),
                   ('SISTEMA HIDRAULICO',
                    ['RESERVORIO Y NIVEL DE ACEITE',
                     'ESTADO DE ACEITE',
                     'BOMBA HIDRAULICA',
                     '!CILINDRO HIDRAULICO, PASADORES Y BUJES',
                     '!MANGUERAS DE PRESION',
                     '!FUGAS HIDRAULICAS'])]),
 'telehandler': ('Telehandler',
                 [('ESTRUCTURA',
                   ['Chasis, carrocería y estructura ROPS/FOPS',
                    'Soportes de motor y transmisión',
                    'Pintura, aseo y limpieza general',
                    'Extintor de incendios (presión, carga y fecha)']),
                  ('SISTEMA DE ELEVACIÓN Y BRAZO TELESCÓPICO (ESPECÍFICO TELEHANDLER)',
                   ['!Estado del brazo telescópico / pluma (sin fisuras, deformaciones o desalineación)',
                    '!Almohadillas / Patines de desgaste (Wear pads - alineación y fijación)',
                    '!Mangueras y cadenas de guiado interno del brazo',
                    '!Pasadores de bloqueo y bujes del brazo telescópico',
                    '!Porta-herramientas / Acople rápido y pasador de seguridad de horquillas',
                    '!Estado de horquillas / uñas (ausencia de grietas, desgastes o torceduras)']),
                  ('SISTEMA DE ESTABILIDAD Y MOMENTO DE CARGA',
                   ['!Estabilizadores / Patas hidráulicas de apoyo (cilindros, platos y fugas)',
                    '!Indicador / Sistema de Momento de Carga (LMI) y alarmas de sobrecarga',
                    '!Tabla de capacidades de carga (visible y legible en la cabina)',
                    '!Nivelador de chasis / Inclinómetro (Frame leveling)']),
                  ('SISTEMA DE DIRECCIÓN Y RODAMIENTO',
                   ['Llantas (presión, pernos ajustados, desgaste o cortaduras)',
                    'Ejes delantero y trasero / Mandos finales (fugas de aceite)',
                    'Conmutador de modos de dirección (2 ruedas, 4 ruedas, tipo cangrejo)']),
                  ('SISTEMA DE FRENO Y TRANSMISIÓN',
                   ['!Freno de servicio / Potencia de frenado',
                    '!Freno de parqueo / Freno de emergencia',
                    'Mangueras y nivel de líquido de frenos (sin fugas)']),
                  ('CABINA Y MANDOS DE CONTROL',
                   ['!Cinturón de seguridad (anclajes y retractor en buen estado)',
                    'Asiento ergonómico (ajustes y suspensión)',
                    'Joysticks / Palancas de control de mando (regreso a neutro)',
                    'Tablero de instrumentos, horómetro y medidores de nivel',
                    'Espejos retrovisores (central y laterales) y vidrios/parabrisas',
                    'Pito / Bocina y alarma sonora de reversa',
                    'Pedales y acelerador (limpios y funcionales)']),
                  ('SISTEMA ELÉCTRICO Y LUCES',
                   ['Batería, bornes, cables y portafusibles',
                    'Luces frontales de trabajo, traseras y direccionales',
                    'Luz de stop, licuadora / circulina estroboscópica',
                    'Sistema de arranque y alternador']),
                  ('MOTOR Y SISTEMA DE COMBUSTIBLE',
                   ['Nivel de aceite de motor y refrigerante',
                    'Correas, ventilador y rejillas de protección',
                    'Tanque de combustible, tapa, medidor y ausencia de fugas',
                    'Mecanismo acelerador y apagador de motor',
                    'Exhosto / Sistema de escape (silenciador y humo)']),
                  ('SISTEMA HIDRÁULICO',
                   ['Reservorio y nivel de aceite hidráulico',
                    '!Bomba hidráulica (ausencia de ruidos o fugas)',
                    '!Cilindros hidráulicos (elevación, extensión, inclinación, estabilizadores)',
                    '!Mangueras de alta presión y acoples (sin desgaste ni rozamiento)'])]),
 'retroexcavadora': ('Retroexcavadora de oruga',
                     [('LUCES', ['De trabajo delanteras (Nocturno)', 'De trabajo traseras (Nocturno)']),
                      ('CABINA',
                       ['Espejos laterales',
                        '!Cinturón de seguridad',
                        '!Extintor de incendio',
                        'Asiento en buen estado',
                        'Vidrio panorámico en buen estado',
                        'Indicadores (hidráulicos-refrigerantes-horómetro-corriente-aceite motor)',
                        '!Control ingreso humo (tubo de escape)',
                        'Alarma de retroceso-pito',
                        'Escalera y apoyos de acceso',
                        'Baterías y cables']),
                      ('ESTADO MECÁNICO',
                       ['Control de fugas hidráulicas',
                        '!Estado de pasadores',
                        'Orugas tensionadas/Vena 1/2"',
                        'Mecanismo de giro (Tornamesa)',
                        'Corona de tornamesa en buen estado',
                        '!Mandos de avance',
                        'Mando de estacionamiento',
                        '!Estado general desgarrador (balde)',
                        'Mandos del levante del brazo',
                        'Mando Final',
                        'Cilindros en buen estado',
                        '!Compartimiento del motor aseado',
                        'Manguera de agua y de alta presión',
                        'Zapatas',
                        'Rodillos Inferiores - Superiores',
                        '!Kit para derrames',
                        '!Certificación de Operador y Equipo'])]),
 'bomba': ('Bomba de concreto',
           [('BOMBEO', ['HORÓMETRO']),
            ('MOTOR DIÉSEL',
             ['Verificación y apriete tuercas y tornillos',
              'Verificación nivel y complete de aceite',
              'Verificación de fugas de aceite',
              'Verificación estado del tanque de combustible y limpieza',
              'Verificación filtros de aire, aceite y combustible',
              'Verificación estado del sistema de inyección',
              'Verificación sistema de admisión y escape',
              'Verificación estado de la batería']),
            ('TABLERO DE CONTROL ELÉCTRICO E HIDRÁULICO',
             ['Revisión estado estructura externa del tablero (chapa, anclaje, puerta), reparar y pintar si lo '
              'amerita',
              'Verificación de Lectura en: manómetros, potencia y control',
              '!Verificar ajuste de conexiones eléctricas en todos los elementos',
              'Revisión de correcto funcionamiento de luces piloto.',
              '!Revisión de switchs de tablero eléctrico y mandos a distancia',
              'Limpieza general interna y externa del tablero']),
            ('BOMBA HIDRÁULICA',
             ['Revisión estado estructural de la bomba y el banco de válvulas',
              'Verificación de presión de aceite hidráulico y manómetros',
              '!Verificar ajuste de conexiones hidráulicas y mangueras',
              '!Verificación de cilindros hidráulicos de corte y fuerza',
              'Verificación de nivel de hidráulico y temperatura del mismo',
              'Verificación de mandos hidráulicos y solenoides de control.',
              'Limpieza general de depósitos, sistema y conexión hidráulica']),
            ('ESTRUCTURA',
             ['!Revisión unidad de tolva con mezclador y anillo de corte',
              '!Verifique que el equipo este nivelado y anclado correctamente',
              '!Verificación de sistema de vibración y rejilla de vaciado',
              '!Verificación de cilindros de concreto y empaques',
              '!Sistema de suspensión y tiro de arrastre',
              '!Verificación de sensores y actuadores',
              '!Verificación del sistema de engrase y lubricación',
              'Limpieza general de depósitos, sistema y conexión hidráulica'])]),
 'torre-grua': ('Torre grúa',
                [('DOCUMENTOS',
                  ['Seguridad social al día (ARL, EPS, AFP)',
                   'Póliza o seguro contractual (cuando aplique)',
                   'EPP (casco con barbuquejo, botas, gafas, guantes, prot. auditiva, camisa manga larga)',
                   'Tabla de carga en cabina (legible y acorde a la pluma instalada)',
                   'Inspección ONAC torre grúa. Vence: __________',
                   'Certificación eslingas y grilletes. Vence: ________',
                   'Certificación operador. Vence: __________',
                   'Certificación aparejador / señalero. Vence: ______',
                   'Próximo mantenimiento preventivo: __________']),
                 ('ÁREA DE TRABAJO Y BASE',
                  ['Cerramiento perimetral y señalización de la base de la torre',
                   'Base y pernos de anclaje (concreto sin fisuras, tuercas completas y ajustadas)',
                   'Polo a tierra conectado y en buen estado',
                   'Base libre de apozamiento de agua, escombros y materiales',
                   'Área de giro libre de redes eléctricas y obstáculos',
                   'Zona de cargue delimitada, sin personal bajo la carga',
                   'Vientos dentro del límite del fabricante (anemómetro).']),
                 ('LUCES',
                  ['Luz de balizaje punta de torre', 'Contrapluma', 'Extremo de la pluma', 'Luces de cabina']),
                 ('CABINA',
                  ['Acceso a la cabina (escaleras, barandas, plataformas, puntos de anclaje)',
                   'Limpiavidrios',
                   'Estado vidrios cabina',
                   'Puerta de acceso',
                   'Extintor de incendio (carga y vencimiento)',
                   'Botón de parada de emergencia',
                   'Indicadores de tablero (carga, radio, viento)',
                   'Sistema eléctrico (cableado, acoples, iluminación)',
                   'Mandos operativos (retornan a cero al soltarlos)',
                   'Pito o alarma de advertencia',
                   'Silla de operación',
                   'Radio de comunicación con el aparejador (carga y funcionamiento)',
                   'Estado general de la cabina (asiento, aseo, piso antideslizante)']),
                 ('ESTADO MECÁNICO',
                  ['Fugas de aceite en reductores (elevación, giro y carro)',
                   'Tablero eléctrico y transformador (tapas, cables recogidos, ubicación segura)',
                   'Mástil (tramos, pernos de unión y pasadores completos y ajustados)',
                   'Escaleras, plataformas y línea de vida del mástil',
                   'Carro / trolley (poleas, carcasas, guardas, rodillos guía)',
                   'Pluma (perfiles, pernos, soldaduras, alineación)',
                   'Contrapluma (perfiles, pernos, soldaduras, pasarelas, barandas)',
                   'Contrapesos (cantidad según tabla, fijación, sin piezas sueltas ni fisuras)',
                   'Tensores y pasadores de pluma y contrapluma',
                   'Punta de torre']),
                 ('SISTEMA DE FRENOS',
                  ['!Freno de elevación (malacate)',
                   '!Freno del carro / trolley',
                   '!Freno de giro',
                   '!Topes mecánicos de fin de recorrido del carro']),
                 ('SISTEMA DE IZAJE',
                  ['Prueba de mandos en vacío (elevación, giro, carro)',
                   '!Limitadores de fin de carrera (altura de gancho, giro, recorrido del carro)',
                   '!Limitadores de carga máxima y de momento de carga',
                   '!Dispositivos de seguridad (topes, bumpers, anemómetro)',
                   '!Gancho (desgaste, deformación, pestillo de seguridad)',
                   '!Bloque de gancho (pasadores y poleas)',
                   '!Cable de elevación (hilos rotos, aplastamiento, corrosión, enrollado en tambor)',
                   '!Cable del carro (tensión, desgaste, terminales)',
                   '!Eslingas y estrobos (etiqueta legible, sin cortes, nudos ni deformaciones)',
                   '!Grilletes y accesorios (pasador original, sin deformación)',
                   '!Equipos contra caídas no usados como aparejos']),
                 ('ACCESORIOS',
                  ['Botiquín de primeros auxilios',
                   'Conos y cinta de señalización',
                   'Cuerdas guía (vientos) para control de la carga',
                   'Caja de herramientas']),
                 ('OTROS',
                  ['Análisis de trabajo seguro (ATS) diligenciado',
                   'Permiso de trabajo en alturas',
                   'Plan de izaje para cargas críticas o maniobras especiales',
                   'Aparejador / señalero asignado y presente durante la maniobra'])])})
WORK_SITE = "Altos de ValleVerde"
PRE_FORMATS = {'minicargador': ('LOC-FM-53', ['Proyecto / obra', 'Marca', 'Modelo', 'Horómetro']),
 'telehandler': ('LOC-FM-42', ['Proyecto / obra', 'Marca', 'Referencia', 'Horómetro']),
 'retroexcavadora': ('LOC-FM-52', ['Proyecto / obra', 'Marca', 'Modelo', 'Supervisor']),
 'bomba': ('LO-FM-114', ['Proyecto / obra', 'Marca', 'Horómetro']),
 'torre-grua': ('LOC-FM-51',
                ['Proyecto / obra',
                 'Marca',
                 'Serie',
                 'Altura (m)',
                 'Pluma (m)',
                 'Contrapluma (m)',
                 'Peso contrapesas',
                 'Acción preventiva o correctiva',
                 'Grado de acción',
                 'Responsable',
                 'Seguimiento'])}
PRE_NOTES = {'minicargador': ['1. Compruebe el estado del cinturón de seguridad y sustitúyalo si estuviera dañado',
                  '2. Ajuste el asiento de manera que pueda llegar fácilmente a los mandos.',
                  '3. Compruebe el Sistema Bobcat de bloqueo interfuncional (BICSTM).',
                  '4. Repare las piezas rotas o sueltas.',
                  '5. Limpie el área de los pedales/reposapiés.',
                  '6. Compruebe el nivel de aceite del motor.',
                  '7. Compruebe el nivel de fluido hidráulico.',
                  '8. Compruebe el estado y la presión de los neumáticos.',
                  '9. Controle el nivel decarburante, el nivel de refrigerante y el estado del depurador de aire '
                  'en el tablero de instrumentos.',
                  '10.Compruebe la barra de seguridad y los enclavamientos. Cuando la barra está levantada, ambos '
                  'pedales (si están instalados) debe estar bloqueados.'],
 'telehandler': ['1. Compruebe el estado del cinturón de seguridad y sustitúyalo si estuviera dañado',
                 '2. Ajuste el asiento de manera que pueda llegar fácilmente a los mandos.',
                 '3. Compruebe el Sistema Bobcat de bloqueo interfuncional (BICSTM).',
                 '4. Repare las piezas rotas o sueltas.',
                 '5. Limpie el área de los pedales/reposapiés.',
                 '6. Compruebe el nivel de aceite del motor.',
                 '7. Compruebe el nivel de fluido hidráulico.',
                 '8. Compruebe el estado y la presión de los neumáticos.',
                 '9. Controle el nivel decarburante, el nivel de refrigerante y el estado del depurador de aire '
                 'en el tablero de instrumentos.',
                 '10.Compruebe la barra de seguridad y los enclavamientos. Cuando la barra está levantada, ambos '
                 'pedales (si están instalados) debe estar bloqueados.',
                 '11. Usar los EPP y la DOTACION adecuada.'],
 'retroexcavadora': ['Nota: *El incumplimiento de cualquiera de los ítems 4, 5, 9, 14, 18, 20, 24, 28 y/o 29 '
                     'invalida la aprobación de la retroexcavadora por parte del supervisor.',
                     'Para el resto de los ítems que se encuentren en observación (malo) se deberá gestionar en '
                     'campo de acuerdo al requerimiento del supervisor.',
                     'NOTA: EL PLAN DE TRABAJO DEBE CONSIDERAR LOS PELIGROS EN ALTURA, ESPECIFICAMENTE LA '
                     'EXISTENCIA DE CABLES ENERGIZADOS Y LAS DISTANCIAS QUE SE DEBEN GUARDAR EN RELACION A '
                     'ESTOS.'],
 'bomba': ['Verifique que el equipo no presenta objetos extraños dentro de la estructura interna',
           'Verifique que la tubería y los accesorios estén conectados antes de bombear',
           'Verifique que el concreto / hormigón este adecuado para su bombeo'],
 'torre-grua': ['OBSERVACION GENERAL: Manifiesto  haber entendido y comprendido las instrucciones de seguridad y '
                'manejo del equipo brindadas por el supervisor de SST antes de iniciar la labor. Me encuentro en '
                'condiciones optimas de salud y libre del efecto del alcohol y/o sustancias psicoactivas. si un '
                'ítem de frenos, limitadores, gancho, cables o aparejos se califica M, la torre grúa no se opera '
                'hasta su corrección y liberación por el responsable.']}


HAND = "herramienta-manual"
HAND_TYPES = ("Martillo", "Maceta", "Almádena", "Cincel", "Puntero", "Palanca", "Alicate",
              "Llave ajustable", "Llave fija", "Destornillador", "Serrucho", "Segueta",
              "Flexómetro", "Pala", "Pica", "Barra", "Palustre", "Llana", "Tenaza", "Cúter")
EQUIPMENT[HAND] = ("Herramienta de mano", (
    ("Estado general", (
        "!Herramienta adecuada para la tarea y el material",
        "!Cuerpo sin grietas, roturas, deformaciones ni corrosión que afecte su uso",
        "!Superficie de agarre limpia, seca y sin residuos resbaladizos",
        "!Sin modificaciones ni reparaciones improvisadas",
    )),
    ("Componentes según la herramienta", (
        "!?Mango o cabo firme, sin fisuras, astillas ni holguras",
        "!?Cabeza, cuñas y fijaciones ajustadas, sin riesgo de desprendimiento",
        "!?Superficies de golpe sin rebabas ni ensanchamiento por impactos",
        "!?Filos, puntas, hojas o dientes íntegros y firmes",
        "!?Mordazas sin desgaste ni apertura que permita deslizamientos",
        "!?Articulaciones, seguros y mecanismos de ajuste funcionan sin atascarse",
        "!?Protectores y fundas en buen estado",
    )),
    ("Preparación para la tarea", (
        "!Área de trabajo despejada y elementos de protección requeridos disponibles y en buen estado",
        "!Transporte y almacenamiento seguros para la herramienta",
    )),
))


PLUMBING = "herramienta-fontaneria"
ELECTRIC = "herramienta-electricistas"
CONCRETE_TOOLS = "herramienta-concreto"
HAND_CATALOG = {
    HAND: HAND_TYPES + ("Carretilla", "Nivel de burbuja", "Escuadra"),
    PLUMBING: ("Llave de tubo", "Llave ajustable", "Cortatubos", "Tijera para PVC",
               "Terraja manual", "Pinza de presión", "Llave de cadena", "Segueta", "Escariador"),
    ELECTRIC: ("Alicate universal", "Alicate de corte", "Pinza de punta", "Pelacables",
               "Crimpadora manual", "Destornillador aislado", "Guía pasacables", "Cortacables"),
    CONCRETE_TOOLS: ("Palustre", "Llana", "Flota", "Regla de aluminio", "Pala", "Rastrillo",
                     "Carretilla", "Canteador", "Ranurador", "Fratás"),
}
LEGACY_EQUIPMENT[HAND] = EQUIPMENT[HAND]
common, general, preparation = EQUIPMENT[HAND][1]
EQUIPMENT[HAND] = ("Herramientas de obreros generales", (common, general, preparation))
EQUIPMENT[PLUMBING] = ("Herramientas de fontanería", (common, ("Fontanería", (
    "!?Mordazas y dientes de las llaves íntegros, sin desgaste ni deslizamiento",
    "!?Tornillo de ajuste y guías sin juego excesivo ni atascos",
    "!?Disco, cuchilla y rodillos del cortatubos firmes y sin mellas",
    "!?Tijera para PVC con pivote, trinquete y seguro en buen estado",
    "!?Dados de la terraja completos y sujetos al portadados",
    "!?Cadena, pasadores y uniones sin deformaciones",
    "!?Hoja de segueta firme y arco sin fisuras",
)), preparation))
EQUIPMENT[ELECTRIC] = ("Herramientas de electricistas", (common, ("Electricidad", (
    "!?Recubrimiento aislante de los mangos sin cortes ni desprendimientos",
    "!?Marcación de aislamiento legible cuando lo exige la tarea",
    "!?Mordazas y articulaciones alineadas, sin holgura",
    "!?Filos del cortacables y pelacables sin mellas",
    "!?Matrices de crimpado firmes y mecanismo de liberación funcional",
    "!?Punta y vástago de destornillador sin desgaste ni deformación",
    "!?Guía pasacables sin quiebres, con terminal firme",
)), preparation))
EQUIPMENT[CONCRETE_TOOLS] = ("Herramientas de concreto", (common, ("Concreto", (
    "!Sin concreto endurecido que afecte el agarre o el acabado",
    "!?Mangos, cabos y anclajes firmes y sin fisuras",
    "!?Llanas, palustres y flotas con base uniforme y sin rebabas",
    "!?Regla recta, sin abolladuras en la cara de trabajo",
    "!?Pala y rastrillo con hojas o dientes firmes, sin deformaciones",
    "!?Canteador y ranurador sin daños en el perfil",
    "!?Carretilla con batea, bastidor, rueda, eje y apoyos firmes",
)), preparation))


def hand_label(raw):
    fields = json.loads(raw or "{}").get("fields", {})
    return " · ".join(fields[k] for k in ("Herramienta", "Identificación", "Frente") if fields.get(k))


def equipment_points(groups):
    for system, components in groups:
        for component in components:
            label = component.lstrip("!?")
            flags = component[:len(component) - len(label)]
            yield system, label, "!" in flags, "?" in flags


CHECK_STATES = {
    "ok": "Conforme",
    "pending": "Sin verificar",
    "issue": "Novedad",
    "critical": "Crítico",
    "na": "No aplica",
}
INSPECTION_STATES = {
    0: ("Sin novedades registradas", "ok"),
    1: ("Inspección incompleta", "pending"),
    2: ("Revisión requerida", "issue"),
    3: ("Intervención inmediata", "critical"),
}


def equipment_icon(key):
    def wheel(x,y=68,r=14):
        return f'<g transform="translate({x} {y}) scale({r/14})"><circle r="14" fill="#344451"/><circle r="11" fill="none" stroke="#61717d" stroke-width="3" stroke-dasharray="3 3"/><circle r="7" fill="#ff9a30"/><circle r="3" fill="#fff0d8"/></g>'
    cab='<path fill="#354653" d="M43 49l5-29h30l10 29z"/><path fill="#a7d2db" d="M49 44l4-20h11v20zm19-20h7l7 20H68z"/><path fill="#e9f7f7" d="M53 24h9L50 37z"/><rect x="46" y="17" width="34" height="5" rx="2"/>'
    vents='<path d="M0 0h15M0 4h15M0 8h15" stroke="#713e27" stroke-width="2"/>'
    if key == PLUMBING:
        art = '<path d="M24 72V35Q24 16 43 16H78" fill="none" stroke="#536975" stroke-width="17"/><path d="M12 62h24v10H12zM65 4h12v24H65z"/><g transform="rotate(29 106 43)"><rect x="98" y="24" width="16" height="63" rx="6"/><path fill="#374e59" d="M81 4h34v33H81v-9h21V14H81z"/><path stroke="#ffb95b" stroke-width="4" d="M106 49v25"/></g>'
    elif key == ELECTRIC:
        art = '<path d="M82 4L52 46H75L63 84L105 32H83L97 4Z" fill="#ffb51b" stroke="#db6900" stroke-width="3"/><path stroke="#465864" stroke-width="8" fill="none" d="M25 11L43 49M45 11L27 49M122 8v45"/><path stroke="#f47418" stroke-width="12" d="M25 48L14 76M44 48L52 76M122 45v32"/><circle cx="35" cy="34" r="5" fill="#ccc"/>'
    elif key == CONCRETE_TOOLS:
        art = '<path d="M9 58L103 35L151 53L57 79Z" fill="#526470"/><path d="M9 53L103 30L151 48L57 74Z" fill="#afc1c9"/><path d="M50 55V33L104 20V41" fill="none" stroke="#394e59" stroke-width="7"/><path d="M45 32L106 17" stroke="#ee7116" stroke-width="17"/>'
    elif key in HAND_CATALOG:
        art = ('<g transform="rotate(38 80 44)"><rect x="54" y="13" width="12" height="82" rx="5" fill="#ac5219"/>'
               '<rect x="52" y="52" width="16" height="43" rx="6"/><path d="M38 6h33q12 1 18 15L71 15l-5 8H48V18H38z" fill="#405563"/>'
               '<path d="M56 64h8m-8 8h8m-8 8h8" stroke="#ac5219" stroke-width="3"/></g>'
               '<g transform="rotate(-43 80 44)"><path d="M73 20a16 16 0 0 1 0-29V9h14V-9a16 16 0 0 1 0 29v51a12 12 0 1 1-14 0z" fill="#566e7a"/>'
               '<path d="M80 25v41" stroke="#b7c7cb" stroke-width="5"/><circle cx="80" cy="81" r="6" fill="#ffdeac"/></g>')
    elif key=='minicargador':
        art=cab+f'<path d="M18 37h25l9 16h36l13 14H22z"/><g transform="translate(23 43)">{vents}</g><path d="M35 28L94 53l18 16" stroke="#ad4f19" stroke-width="11" fill="none"/><path d="M35 25L94 50l18 16" stroke="#ffab3d" stroke-width="7" fill="none"/><path fill="#475864" d="M106 48l12 16 30 12h-39z"/><circle cx="35" cy="26" r="4" fill="#425663"/>'+wheel(38)+wheel(82)
    elif key=='telehandler':
        art='<path d="M16 47L104 10l4 10-86 37z"/><path fill="#475864" d="M103 12l30-10 3 7-30 10zM132 5h5v36h20v3h-25z"/>'+cab+'<path d="M12 43h29l8 6h45l17 12-7 8H12z"/><path fill="#ffbe54" d="M14 44h25l6 7H14z"/>'+wheel(30,66,16)+wheel(93,66,16)
    elif key=='retroexcavadora':
        art='<rect x="10" y="60" width="91" height="21" rx="10" fill="#374650"/><rect x="14" y="64" width="83" height="13" rx="7" fill="#7c909c"/>'+''.join(wheel(x,70,6) for x in range(22,99,14))+'<path d="M68 51L100 6l12 2 27 47-7 3-28-39-23 38z"/><path stroke="#465662" stroke-width="3" d="M77 34L98 9m17 1 17 30"/><circle cx="105" cy="12" r="4" fill="#455560"/><path fill="#485963" d="M132 48l14 9-6 19-31-3 19-10z"/><g transform="translate(-7 3) scale(.94)">'+cab+'</g><rect x="9" y="41" width="40" height="16" rx="5"/><path d="M10 52h73v7H10z" fill="#bd581a"/><g transform="translate(17 45)">'+vents+'</g>'
    elif key=='torre-grua':
        truss=''.join(f'M{x} 28l7-9 7 9' for x in range(10,149,14))+''.join(f'M55 {y}l12 6-12 6' for y in range(29,76,12))
        art=f'<path d="M14 19L61 3l78 16M115 29v26m8-26v26" stroke="#52636e" fill="none" stroke-width="1.6"/><path d="M54 20l7-17 7 17M10 19h140v10H10zM55 29h12v49H55z{truss}" fill="none" stroke="#ea711b" stroke-width="2.4"/><path fill="#435461" d="M39 76h44v6H39zM12 29h24v11H12zm55 1h15v15H67z"/><path fill="#a0d6dc" d="M70 32h9v9h-9z"/><path d="M112 53h14l-4 8h-6z"/><path d="M119 61v5a4 4 0 1 0 5 4" stroke="#374552" fill="none" stroke-width="3"/>'
    elif key=='bomba':
        art='<path d="M6 69l32-11h92v7H40L6 73z" fill="#495b68"/><path d="M23 57V34l10-10h60l8 10v23z"/><path fill="#ffb749" d="M24 34l10-10h59l7 10z"/><rect x="29" y="38" width="29" height="15" rx="2" fill="#354957"/><g transform="translate(33 42)" stroke="#fff">'+vents+'</g><path fill="#617580" d="M103 33h48l-13 22h-24zM128 55h6v12h19v6h-26zM48 24v-9h-6v-4h11v13z"/><path d="M101 32h51v5h-51zM15 76h15v4H15z"/><path stroke="#465767" stroke-width="4" d="M22 64v12M114 63v15"/>'+wheel(77,68,14)
    else:
        art='<path d="M12 78h136M19 42v35m37-35v35m36-39v39m19-39v39m19-30v30m14-30v30M24 65l66-33" stroke="#526572" stroke-width="4"/><path d="M8 24h26l-5 19H14zm28 0h27l-6 19H42zM84 24h34v19H84zM123 12q14-11 28 0v29l-14 16-14-16z"/><path d="M10 24l9-8 12 8m6 0 12-12 12 12m63-9h26v6h-26zm0 17h26v6h-26zM87 43h28l-12 13h-6z" fill="#657987"/><path stroke="#ffaf3b" stroke-width="4" d="M22 60l64-32M137 56L110 20"/><rect x="82" y="20" width="38" height="6" rx="2" fill="#344957"/>'
    return f'''<svg class="equipment-icon" data-art="{key}" viewBox="0 0 160 88" aria-hidden="true" xmlns="http://www.w3.org/2000/svg">
    <circle cx="80" cy="44" r="42" fill="#ffe4bc"/><ellipse cx="80" cy="81" rx="74" ry="4" fill="#dfc6ab" opacity=".66"/>
    <g fill="#f78722" stroke-linejoin="round" stroke-linecap="round">{art}</g></svg>'''


def inspection_code(key):
    if key == "domat":
        return "LOC-FM-117-V01"
    return PRE_FORMATS[key][0] + " · V01" if key in PRE_FORMATS else ""


def check_answers(data):
    for answer in json.loads(data):
        label, state = answer[:2]
        yield label, state, answer[2] if len(answer) > 2 else ""


SST_QUERY = """SELECT equipment, id, reviewed_at, username, answers, notes, severity, action, closed_by,
              closed_at, operator_name, operator_id, operator_job, signed_at, signature_photo, pre_data
              FROM inspections WHERE reviewed_at >= ? AND reviewed_at < ? ORDER BY reviewed_at, id"""


def sst_rows(day):
    with connect(EQUIPMENT_DB) as db:
        return db.execute(SST_QUERY, (day, day+"T")).fetchall()


def sst_pdf(day):
    batch = []
    for key, identifier, *row in sst_rows(day):
        inspection_document(key, identifier, row, batch)
    if not batch:
        return None
    pages = []
    photos = {}
    for group, images in batch:
        photos.update({len(pages)+n: resources for n,resources in images.items()})
        pages.extend(group)
    return assemble_pdf(pages, photos, {}, False, False, False, bool(photos), "0.79 0.58 0.37")


def sst_page(day):
    with connect(EQUIPMENT_DB) as db:
        days=db.execute("""SELECT substr(reviewed_at,1,10), count(*),
            sum(CASE WHEN severity=3 AND closed_at IS NULL THEN 1 ELSE 0 END)
            FROM inspections GROUP BY 1 ORDER BY 1 DESC""").fetchall()
    day=day or (days[0][0] if days else concrete_today())
    calendar=[]
    for d,count,alerts in days:
        if not valid_fundida_day(d):
            continue
        calendar.append(f'<li><a href="/sst?fecha={d}#jornada">{date.fromisoformat(d):%d/%m/%Y}</a> · Registros · {count} · Alertas abiertas · {alerts} · <a href="/sst/pdf?fecha={d}">Descargar PDF</a></li>')
    rows=sst_rows(day)
    entries={"Equipos":[], "Herramientas":[]}
    for key,ident,when,user,answers,notes,severity,action,closer,closed,operator,document,job,signed,photo,raw in rows:
        fields=json.loads(raw or "{}").get("fields",{})
        name=EQUIPMENT.get(key,(key,))[0]
        if key in HAND_CATALOG:
            name+=" · "+hand_label(raw)
        state="Alerta cerrada" if severity==3 and closed else INSPECTION_STATES[severity][0]
        checks=list(check_answers(answers))
        findings="".join(f'<li>{escape(label)} · {CHECK_STATES[status]} · {escape(obs)}</li>' for label,status,obs in checks if status not in ("ok","na"))
        all_points="".join(f'<li>{escape(label)} · <b>{CHECK_STATES[status]}</b> {escape(obs)}</li>' for label,status,obs in checks)
        details="".join(f'<li>{escape(k)} · {escape(v)}</li>' for k,v in fields.items() if v)
        follow=f'<p>Cierre · {escape(closed)} · {escape(closer or "")} · {escape(action or "")}</p>' if closed else ""
        entries["Herramientas" if key in HAND_CATALOG else "Equipos"].append(f"""<article class="module">
        <strong>{escape(when[11:])} · {escape(name)}</strong>
        <p>Registro {ident:05d} · {escape(operator or user)} · {escape(job or "")}</p>
        <span class="equipment-state {"critical" if severity==3 and not closed else "pending"}">{state}</span>
        <ul>{findings}</ul><p class="notes">{escape(notes)}</p>{follow}
        <details><summary>Ver los {len(checks)} puntos y datos de la inspección</summary>
        <p>Usuario · {escape(user)} · Firma · {escape(signed or "Sin firma vigente")}</p>
        <ul>{details}</ul><ol>{all_points}</ol></details></article>""")
    groups = "".join(f'<section><h2>{label} · {len(items)}</h2>' + ("".join(items) or "<p>Sin preoperacionales para esta fecha.</p>") + "</section>" for label,items in entries.items())
    download=f'<a class="back" href="/sst/pdf?fecha={day}">Descargar todos en un PDF</a>' if rows else "<p>No hay inspecciones para esta fecha.</p>"
    return f"""<section class="module"><h2>Preoperacionales por fecha</h2>
    <p>Consulta de equipos y herramientas de mano · Solo lectura</p>
    <form class="report-actions" action="/sst"><label>Fecha de inspección<input type="date" name="fecha" value="{day}" required></label>
    <button>Consultar</button><a href="/sst">Última jornada</a></form>
    <details><summary>Historial por fecha · {len(days)} jornadas</summary><ul class="work-list">{''.join(calendar)}</ul></details>
    </section><section id="jornada" class="module"><h2>{date.fromisoformat(day):%d/%m/%Y} · {len(rows)} {"inspección" if len(rows)==1 else "inspecciones"}</h2>
    {download}</section>{groups}"""


def inspection_pdf(key, identifier):
    with connect(EQUIPMENT_DB) as db:
        row = db.execute("""
            SELECT reviewed_at, username, answers, notes, severity, action, closed_by,
                   closed_at, operator_name, operator_id, operator_job, signed_at, signature_photo, pre_data
            FROM inspections WHERE equipment = ? AND id = ?
        """, (key, identifier)).fetchone()
    if row is None:
        return None
    return inspection_document(key, identifier, row)


def inspection_document(key, identifier, row, batch=None):
    when, user, answers, notes, severity, action, closer, closed_at, operator, document, job, signed_at, signature_photo, raw_pre = row
    pre = json.loads(raw_pre or "{}")
    rows = list(check_answers(answers))
    machine, original = LEGACY_EQUIPMENT.get(key, EQUIPMENT[key]) if not pre or pre.get("legacy") else EQUIPMENT[key]
    system_by_label = {label: system for system, label, _, _ in equipment_points(original)}
    grouped = {}
    for number, (label, state, observation) in enumerate(rows, 1):
        system = pre["groups"][number-1] if pre else "Verificación por componente"
        if not pre:
            system = system_by_label.get(label, system)
        grouped.setdefault(system, []).append(
            (f"{number}. {label}", CHECK_STATES[state], observation)
        )
    sections = [
        ("Datos de la inspección", [
            ("Equipo", "", machine),
            ("Fecha y hora", "", when),
            *[(k, "", v) for k, v in pre.get("fields", {}).items() if v and k != "Formato" and (k != "Proyecto / obra" or len(v)>57)],
            ("Estado al registrar", INSPECTION_STATES[severity][0], f"{len(rows)} componentes registrados"),
        ]),
        *grouped.items(),
        ("Novedades generales", [("Observaciones del turno", "", notes or "Sin novedades registradas.")]),
    ]
    if pre and not pre.get("legacy") and severity == 3 and key in ("retroexcavadora", "torre-grua"):
        warning = ("No procede la aprobación por el supervisor." if key == "retroexcavadora"
                   else "No operar hasta corrección y liberación por el responsable.")
        sections[0][1].append(("Al registrar", "Alerta", warning))
    if severity == 3:
        sections.append(("Seguimiento de alerta crítica", [
            ("Estado de la alerta", "Cerrada" if closed_at else "Activa",
             f"{closed_at} · {closer}" if closed_at else "Intervención inmediata pendiente de cierre."),
            ("Intervención documentada", "", action or "Sin intervención registrada."),
        ]))
    signature = (
        ("Firma", "Confirmada con contraseña" if signed_at else "Sin firma registrada"),
        ("Nombre del operador", operator or "Sin consignar"),
        ("Cédula", document or "Sin consignar"),
        ("Cargo", job or "Sin consignar"),
    )
    compact = True
    header_fields = dict(pre.get("fields", {}))
    if key == "domat":
        header_fields.setdefault("Formato", inspection_code(key))
    return checklist_pdf(machine, identifier, sections, matrix_sections=grouped.keys(),
                         compact=compact, inspection_signature=signature,
                         signature_image=pdf_jpeg(signature_photo) if user == ADMIN_USERNAME and signed_at and signature_photo else None,
                         single_page=key=="domat" or key in HAND_CATALOG, inspection_header=header_fields, batch=batch)


def pdf_text(x, y, value, size=9, font="F1", color="0.27 0.13 0.03"):
    encoded = value.encode("cp1252", errors="replace")
    safe = encoded.replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)")
    return f"{color} rg BT /{font} {size} Tf {x} {y} Td (".encode() + safe + b") Tj ET"


LOCONSTRUIMOS_LOGO_BASE64 = "/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAMCAgICAgMCAgIDAwMDBAYEBAQEBAgGBgUGCQgKCgkICQkKDA8MCgsOCwkJDRENDg8QEBEQCgwSExIQEw8QEBD/2wBDAQMDAwQDBAgEBAgQCwkLEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBAQEBD/wAARCABBANYDAREAAhEBAxEB/8QAHQABAAICAwEBAAAAAAAAAAAAAAUGAQcCBAgDCf/EAD8QAAECBgECAwQHBgMJAAAAAAIBAwAEBQYHERITIQgiMRQyQVEVGGFlcZTiFiMzUnWRN4GzCTQ1NkJDYqGy/8QAGwEBAAMAAwEAAAAAAAAAAAAAAAUGBwEDBAL/xABAEQACAAQDAwUNBwQDAQAAAAAAAQIDBAUGESESMUFRUmFx0QcTFBYXIlSBkZKhseEVMjVCcsHCI3OC8ERisuL/2gAMAwEAAhEDEQA/AP1TgBACAMb1BvLeCrTeVMcyM8VNmrypYTAFxNOuiiC/IiTyov4rFcn4vsVNNcibVwKJcNr58CXlWC5zpffoJETh6izMPsTLITEs8DrTgoYGBIQkK+ioqeqRYJcyCbCo4Hmnua1RExQuBuGJZM+kfZwIAQAgBACAEAIAQAgBACAEAIAQAgBACAEAIAQAgBAEZcNyUS1aY5WK/UGpOUa9TNe5L8BFE7kS/BERVWI66XWks9PFVVsxQQLl+SW9voR6qOiqK+cpFNC4onwX+6dbPOt25WvfLlUKz7Ap0zLSL20UG1QX32/iTp70239iL9iqu9RhF5xlecbVP2XYYHDLe/LSJrlif5V0cfgahbsOW7DUnw+6xKKNblvSfIl+Z/70lip3hYpy0JRqtyTIVgg2hy4j7M0XwHiqcjRPiux38kicpe45TOjyqp77++Ky2U+TLLN9OvsIyd3RKhVGciUu9Lg/vP18CpU2vZK8PtYGkViXKcorxqoNEarLup8SYc1+7P5jr8R7osVimuWIO5nVqmq4dunb05r6YX+V9D9nEmp9HaMaye/0z2Jy38v+S4rpX0PQlk3/AG3f9O9voE5yMETryzmheYJfgY/30qbRddljdMP4koMSU/f6KPN8YX96Hoa/fc+BmN0tFXZ53eqmHLkfB9TLJE+RggBACAEAIAQAgBACAEAIAQAgBACAEAIAQAgBAGusmZpt2wGjkWFCpVlR8sm2ekaVU7K6Se78F4+8vbtrvFCxZj234Zhclf1J/NXD9T4dW8s9hwtV3yJR/clcYn+y4/I0/b9lZDzvVhuW6552VpG16b5BxDjvuEs18vhzXt81JUVIyy3WC+90SpVwusbgkcHuWXJBD/J/EvFZdrVg+T4Jb4VFN4//AE/2XwLhVcgWhjCV/YPENFCp1t4umZsirydX02ZJ3ecTv5U7J6dtcYtlbiS2YRgVlwzJU2oemnna8sTWsT6Ny45EBTWauv8AG7le5mxKWuumnIluhXz6TrMYnzbWJVbjqmSJqRrDgq4EkMy4IB8UAibJAD8BEk/GPNDg3F1fL+0KivcE96qDN5J8E3C8lyPJNdZ3RYhw/TR+CyqNRylo4mlm+nVZ+1o5UfKi7exxnqhi04o8FnH2URtz+Uj49k7+jodu3w1uPuhxhk3YcaScnu22vNfS+H+S06j5qsPKJK64bmZpa7KfnLq4+p69ZB3dh257Bnm74xZUZmbkgTrAMuXOYZBe/bXZ9tU18FXXqi91iEveBbhhucrxhmY4oFrknnElv/yh+PWSdtxRR3mU7dfIUonpm9E3/F/DqLrjDxB0m5ehRbvJqm1QkQAmN6l5kvxX+GS/Jey/BdrqLdhHum0t32aS55S527P8sT/Z9D9RAX/Bk+3Z1FH58rf/ANl2rpXrNxIu0jVkyjmY5AgBACAEAIAQAgBACAEAIAQAgBACAEAIAhb0q8xQLQrVblEFX5GQfmGuXpzEFVN/5okRN+ro7ba6isl/eggia60tD222nhq6yVIj3RRJP1s854YtG1azKVnI+QZwpmVpL+zGYVTE3FRDJx31VxVUhRB+Kqu0XtGB4CsluuEqoxDfItqGU9U9Vnlm4ouXfojU8WXKro5kmz2xbLjXDR5bklybtWWOfvO/s1zjlt48k3KJbrS9KZnnPIpB8iIfTt/2wXap6rpV1Yai+3rHsx2+wwuTSrSKN6Zrk03fpWvK0RMq1W3CstVd1iUye9VAtcn/ALxenImbPx5iq2MdymqdLpMVAx09PPCnVL5oP8g/+Kf5qvrGh4YwfbsMSsqeHamPfG976uRdCKjesQVl7jznRZQLdCty7X0lz1FtyIMgrvsi275pi0y4pAXxHatPD5XWS/mAvVF/9L8UVIhr3h+gxBTunroNpcHxXSnwJC23SqtM7v1LFk+PI+ho0ureR/D3Nk43zuKzjLap3T2dFX1+PSLa+vcC+xV7ZK5d/wC5rMzgzqKFv1wr+P8A5fRmXvatWM4cn/RqvhF2/NdJKV3HNj5vo5XnYsyFNqTpKD4uN8W3HkRFUHgTfE+6ecd73vzdokLjhazd0Kl+1rPF3ua9+mSbXCJcH0r4nkor7ccJT/ALhDtwLcs+HLC+TofwNk40tut2lZ8lQbgqqVCcl+e3BIiEBUlUQEi0qoKdk2ifhqNBwrbKyz2qVR10zbmQ55vV8dEm9XlylUvdbT3GujqKWXsQPh83pylpixkUIAQAgBACAEAIAQAgBACAEAIAQAgBACAKvlH/AA3uf+kzX+mUVzGH4BWf24vkyVsX4nT/AK4fmjWPhkkJKqWNX6bUZVqZlZif4OsuihAYqyG0VFjO+5HTyquzVMifCooYo8mnqmtlby390CbHIucmbKbUSg0a3rzmSnhyzPSsuUqsy1FsoLblLcmG5MGAmRdE0JCXaIgDx7j9u9xr9LSyKKUpFPAoYFuSWSRn86dMqI3NmxOKJ729Wbij0HWIAQBwdabebJl0BMDRRISRFQkVO6Ki+qR8RwQxwuGNZpnKbhea3kXSZK1baRKHRmKbTeZq6koxwbUiL1LgndVXSf2T5RH0VPb7XD4LSwwS1nnsrJavoO6pq59ZH3yojcUW7NvN5EtElmdBmOQYgCv5AvelY4s6p3vXGJt6QpTSOvNyoCTpIpiKcUIhRe5J6qkAcrCvSlZEs+l3tRGJpmRq7PXYbmgEXRHkqeZBIkRe3wVYAnvSAMwBqnO+dmsIjbhu2ytYS4J0pPtOJL9DXHze4XL3vTt6QBtWAMwAgDCrqAMwAgBAGIAzACAEAVfKP+G9z/0ma/0yiuYw/AKz+3F8mSti/E6f9cPzRrjwqf8AKdZ/qKf6IRQe43+F1H9z+KLX3RfxCV+j+TNc/wCz/wD+G3//AFWX/wDlyNhM/Oznq58gZHz5RfDrad3zFqUx2USbn52XIgemFVs3VRFEhIhQG9IAkiKSkpbQU0BDUVzInhoz3aeOZjIs/d1sXkTbSy08ZE7LEbnSQ0RSLpqJ6XkKoJDzRR2KEgHzngyH4nc63nZTeR6laVtWU+5KBKSBmJvK26TPNRExQ1IgMuRqqCKgiD3VYA2jjixsuYmtqvUq48q/tLJPz0rT6MZtm7MyKPPtsq8TjhEoqiOovSXmI8UVC0qosZeJ8dPSNy3k24Yc+TaiUOfqzOHuPtVKvbDV8SNo06jU5uh0uafbr0xPttl7QSMiqG6655uxGRcyXZEHr6bodVX0yusu3SIEpUuJqa4ktfNz1ieu9558WdW0trI1t4vLiuO2cXSsvQ7pq8qtGu4JFmblag4289KnTimBBxwCRT49RB8yqqoAqu1Xa3ezxxJTadxbSlxZJ55vJpRJN9GeXLlkdq0KjdtsZO8PV8YxuF/MNdr1RuupC3U2ZiYdKXIUdYQ2lQzLqAovkmyRFTSEPFdamDk+vivqeSZLL80t1VW9KbYbMqyVLmLf2rQr0hUjcTmDamjvV3zJC4oOlRO8Acaw1VMjeEBy4TzNVq07ak045PMuMuNOGJdMRkpglc28Ic0cQy5b2if9KaA7NEtW5LH8GFwXxI5DrjjtdlqXMyTDcy60lKRueQCBgkc8qGjnm4oO9d9wBI2TYF8UHw+XNmyvZVuGp1Gr2TNJISxzz5JINkgm2YOk4pI4iNj3FB1yVEVfVQOc3dV0B4AZW4kuisDWDnOP0j9IPe1qn0yQ663Ln7nl9fd7enaAOlm657nlML4EqEpctWYmp+Vkym5huedF2ZVZeXVVcNC2aqqqq8lXaqsAd7xHyt53R4qLXxtbmQq5bktcFFluqUpPPg02vUnFcPpAYoRKDWvhvttdQBTbIxnkS8spXfhFc3XRK0O0lemVd9qeIpgkUQFOHURETzbVFJU7dk2W0AtmF88XxQvCPd17VCpzFXqlvVIadTH50yfNtHxlhbVwi2pi2cwRJyX0RB9NJAEQ1iLLc3h4vEWfiAro176NK4Bl/anel0EFXOjz6mkLinucOny8nHXmgCZyHk7NOTfDFaN4WqFWamJieelLkdooEMw4LJE2LgI3okbMh5EgaRCVBXy7gB4OrxaeyPU7aYypcz8kckRMW9cMtydN4dK4bbvVMW1Dv5R4qaEqqPk2gHqXJ92v2Fjq5LzlZUJl+i0yYnGWj3wNwAVRQtd+PLW9fDcAeScf4cy/nCwlzNO5+rEjXJ45l6nsDMPNy7KtOECoZNmiMCpAvZsNCOl0XdIAsmcLszPRG8b4BayE23cNzoLdVuOWaWWJ1DeRpsRJF5JraqZDxI1EdceRCoFevOlZJ8IV12pX5HK1VuqiVybWWqFMqBn+8QVHqKIE4aIqiexNNEJIKKpIqooHtqAIS+KVM1yza5RpNNzE7T5hhlPmZNqgp/fUQ+IKOZcbVUUkr70cESXW1oe62VENLWyZ8e6GKFvqTPP+Asm2zY0rVKDdUw7IdeYR9t5WTMUJBQSbJBRVFU4p8PnvUYf3NcWW/Dsufb7nE5bcWabTyzSyafFPQ03GdhrLxNlVdDDtrZyyTWe/NNcq1NT03Cls0JyaW2/FnU6OE26rrrchR56XQ1765dN8eSptdKsap5QsNelL2RdhSPFG9ejv2rtL3f1kYZvu3bWJ3M9QkrztanS8gFzNSc0T030k7G6K+flz5GhI4hIpL5ljnyhYa9Kh9kXYPFG9ejv2rtMYnsvENk3mGSL+zXUL4uaXFRlJmdlJpAY7KPLz9QzJBUkHZcR5Lodoio8oWGvSofZF2DxRvXo79q7T55UsfEd33s9knHmbqjY1xTianXpGUmlB9dIKmnTVs2yJETlolEtbUdqqq8oWGvSl7IuweKN69HftXaTuH6Lg/F9HrsrVMq1G5Kjc21qc3MNTTYGX84N6LTm+/VIiPaJok9I89VjrC9XJikzKpZPoi7Dh4QvT/wCO/au0m5i6sdOTU0+5dds1B+aJoin5+izRuqraaEzZFEbcc1rZIoIuk8sViPEGHoo4o4qmVHFFl50UETem5tZbLi6dMz48Tr1nn4O/h2kjk7CtE8QeMKXQ7cvtJeXGqlVnamcn7Qc0903WjQg5N8F256fBBQUTUaVYp1JUUcM+imd8gibe1yvc8+Tky4ZENVUk6hmuRUQuGNb0yZzLgUstVSx6il0pSv2Om1mlD2Lr+1bNguO+Y8P4Gt+b3vs7zB0FXyX4XLhuS/KjkPHeZK9aNRrLYNVBsDedFwR7IgEDoEIJ6oC7EVVePHekAn7F8MVmWfiCtYlfqM7Ps3GhnUp/SNOk6oiIk2KbQEDgCiK8u6Lve1gCqUDwoXLS8Z3fiupZgm6lSq+EgFM68i4QUoWJgnjQGifUf3mxRUHh3FFXfpAG1qLiqmyeHJfDtZnzn5EaL9CzEy230TdBW1BTEdlwXS7Tuul+cAeej8B9yzdIS2p/PFQeosi4TtNkCp7hS8uZGqkfSWY4IqoR+6idyVd+qKBsa+PDA9edh47sor4GWKw22m1mvo7n7YgNtgnk6qdP+H8y9YAnrqwOdzZ7trN37UpLJb0kMmtM9i59fj7T5urzTj/vPpwX3Pt7AcrHwSVm5cvLKP7Ue1jdrZgkj7Hw9m5GJb6nNefu/wAqesARmIPDLR8c4vuDFdy1sLmptxTJvTBeyLKqIky23xREcNUJFaQkNFRUXWu6bgDXS+BiqoC2y3na4Rssn+stF6JaVOXL06vR5778+j69+MAbGyH4X7euqy7YtO0LmqtpOWaSnR5iTdMxBxdKrjgIY8nFJFLqIQmikSouiVFA6OHvDFM2FfTuTr5yLUbyuToFLS0xMgYIyJDxUlU3DMy4eVNqiIil2XsqAWTF2FKhZMhddKvG+p285G6HFRZeoA5wYYJHBNlEN09iQuaXXH0/sBqad8DVQljnKHaWcK/SLRqLinNUUm3HAMV15S4vA252RE2barpE3y1AGwLz8KFh3Xjeg2CxVKrJTNrgSUmsOPLMTLSkqKaHyVEICVBXgPFB4jw4omoArtjeD45C8KfeWVsoVe/JijEJ05icRxG2yBUIFNXXXCIUJEJARRHad9ptIA9HwAgCiXXhXH931A6tUaW4xOOrt16UdVpXV+ZJ7qr9ut/bFNvOArHfJzqamVlG97hezn15aPryLDbsU3O1y+8yJmcK3JrPLqIP6tONfvb83+mIbyT4c5sfvfQkfHy8c6H3UPq041+9vzf6YeSfDnNj976Dx8vHOh91D6tONfvb83+mHknw5zY/e+g8fLxzofdQ+rTjX72/N/ph5J8Oc2P3voPHy8c6H3UPq041+9vzf6YeSfDnNj976Dx8vHOh91D6tONfvb83+mHknw5zY/e+g8fLxzofdRf7UtSi2ZRWaDQZcmpVlSPzmpEREu1IlX1VYu9ns9JYqSGioocoFnveb136lauFwn3OodTUvOJkxEoeIQAgBACAEAIAQAgBACAEAIAQAgBACAEAIAQAgBACAEAIAQAgBACAEAIAQAgBACAEAIAQAgBACAEAIAQAgD//2Q=="
LOCONSTRUIMOS_LOGO_SIZE = (214, 65)


PLAN_HEIGHT = 173
PLAN_INK = "0.14 0.22 0.28"
PLAN_ORANGE = "0.84 0.31 0.025"


def plan_axes(indices, limit):
    """Include intervening axes when they fit. Mark gaps in long spans."""
    if not indices:
        return []
    ordered = sorted(indices)
    if ordered[-1] - ordered[0] < limit:
        return list(range(ordered[0], ordered[-1]+1))
    return ordered


def location_panels(meta):
    kind = meta.get("tipo_elemento") or "otro"
    letters = meta.get("eje_alfabetico", "").removeprefix("Eje ").split("-")
    numbers = meta.get("eje_numerico", "").removeprefix("Eje ").split("-")
    rows = {ord(a) for a in letters if len(a)==1 and a in COLUMN_LETTERS}
    cols = {int(n) for n in numbers if n.isascii() and n.isdecimal()}
    points = {(ord(code[-1]), int(code[:-1])) for code in column_codes(meta.get("columna",""))}
    all_rows = rows | {a for a, n in points}
    all_cols = cols | {n for a, n in points}
    if len(all_rows) <= 5 and len(all_cols) <= 11:
        return [(kind, plan_axes(all_rows, 5), plan_axes(all_cols, 11), rows, cols, points)]
    # Keep the sector outline intact, then show dense column grids in readable tiles.
    panels = []
    if rows or cols:
        panels.append((kind, plan_axes(rows, 5), plan_axes(cols, 11), rows, cols, set()))
    for i in range(0, len(all_rows), 5):
        tile_rows = sorted(all_rows)[i:i+5]
        for j in range(0, len(all_cols), 11):
            tile_cols = sorted(all_cols)[j:j+11]
            selected = {(a,n) for a,n in points if a in tile_rows and n in tile_cols}
            if selected:
                panels.append((kind, tile_rows, tile_cols, set(), set(), selected))
    return panels


def plan_circle(x, y, r):
    k = round(r * 0.552285, 3)
    return (f"{x+r} {y} m {x+r} {y+k} {x+k} {y+r} {x} {y+r} c "
            f"{x-k} {y+r} {x-r} {y+k} {x-r} {y} c "
            f"{x-r} {y-k} {x-k} {y-r} {x} {y-r} c "
            f"{x+k} {y-r} {x+r} {y-k} {x+r} {y} c h")


def plan_symbol(kind, x, y):
    yield f"q {PLAN_ORANGE} RG 0.9 w 1 0.92 0.80 rg".encode()
    if kind == "pilote":
        yield (plan_circle(x, y, 7) + f" B {x-5} {y-5} m {x+5} {y+5} l {x-5} {y+5} m {x+5} {y-5} l S").encode()
    elif kind == "escalera":
        yield f"{x-13} {y-7} 26 14 re B".encode()
        for dx in range(-9, 12, 4):
            yield f"{x+dx} {y-7} m {x+dx} {y+7} l S".encode()
    else:
        if kind in ("cimentacion", "zapata"):
            yield f"{x-10} {y-10} 20 20 re B {x-10} {y-10} m {x+10} {y+10} l {x-10} {y+10} m {x+10} {y-10} l S".encode()
        if kind == "columna_pantalla":
            yield f"{x} {y-2} 16 4 re B".encode()
        yield f"{PLAN_ORANGE} rg {x-4} {y-4} 8 8 re B".encode()
    yield b"Q"


def element_perspective(kind, top, height):
    """Illustrative projection only. All geometry is in drawing units."""
    paths = []
    concrete = "0.90 0.91 0.90"
    steel = "0.11 0.32 0.43"
    ties = "0.32 0.46 0.52"

    def path(vertices, color=steel, width=0.9, fill=None, closed=False):
        projected = [(x - .67*y, z - .32*x - .43*y) for x, y, z in vertices]
        paths.append((projected, color, width, fill, closed))

    def box(x, y, z, length, depth, rise):
        a, b, c = x+length, y+depth, z+rise
        path([(x,b,z),(a,b,z),(a,b,c),(x,b,c)], ties, .5, "0.76 0.80 0.81", True)
        path([(a,y,z),(a,b,z),(a,b,c),(a,y,c)], ties, .5, "0.61 0.67 0.69", True)
        path([(x,y,c),(a,y,c),(a,b,c),(x,b,c)], ties, .5, concrete, True)

    def slab(length, depth, rise):
        box(0,0,0,length,depth,rise)
        for x in range(4,length,7):
            path([(x,3,rise+1),(x,depth-3,rise+1),(x,depth-3,rise+5)])
        for y in range(4,depth,7):
            path([(3,y,rise+1),(length-3,y,rise+1),(length-3,y,rise+5)])

    def column(x, y, base, rise):
        box(x,y,base,22,22,rise)
        for dx in (3,19):
            for dy in (3,19):
                path([(x+dx,y+dy,base),(x+dx,y+dy,base+rise+17)], steel, 1.35)
        for z in range(base+3,base+rise,7):
            path([(x+dx,y+dy,z) for dx,dy in ((2,2),(20,2),(20,20),(2,20))],ties,.8,closed=True)

    def beam(x,y,z,length):
        box(x,y,z,length,17,19)
        for dy in (2,15):
            for dz in (2,17):
                path([(x,y+dy,z+dz),(x+length+6,y+dy,z+dz)],steel,1.25)
        for dx in range(3,length,7):
            path([(x+dx,y+dy,z+dz) for dy,dz in ((1,1),(16,1),(16,18),(1,18))],ties,.8,closed=True)

    if kind in ("zapata", "cimentacion"):
        slab(88,76,13)
        if kind == "cimentacion":
            beam(54,30,14,66)
        column(33,27,14,55)
    elif kind == "columna":
        column(0,0,0,78)
    elif kind == "viga":
        beam(0,0,0,105)
    elif kind in ("muro", "pantalla", "columna_pantalla"):
        depth = 9 if kind == "muro" else 14
        box(0,0,0,85,depth,58)
        for x in range(4,85,8):
            path([(x,depth,3),(x,depth,69)],steel,1)
        for z in range(5,59,7):
            path([(1,depth,z),(83,depth,z),(83,1,z)],ties,.8)
        if kind == "columna_pantalla":
            column(-10,-4,0,66)
        elif kind == "pantalla":
            for x in (1,3,81,83):
                path([(x,depth,1),(x,depth,72)],steel,1.45)
    elif kind == "placa":
        slab(104,72,9)
    elif kind == "pilote":
        from math import cos, sin, pi
        def ring(z, radius):
            return [(radius*cos(i*pi/16),radius*sin(i*pi/16),z) for i in range(32)]
        box_color = "0.78 0.81 0.82"
        path(ring(0,14),ties,.5,box_color,True)
        path([(-11.6,7.8,0),(11.6,-7.8,0),(11.6,-7.8,76),(-11.6,7.8,76)],box_color,.5,box_color,True)
        path(ring(76,14),ties,.5,concrete,True)
        for x,y,z in ring(0,11)[::4]:
            path([(x,y,2),(x,y,92)],steel,1)
        for z in range(3,78,6):
            path(ring(z,12),ties,.7,closed=True)
    elif kind == "escalera":
        for i in range(8):
            box(i*10,0,(7-i)*7,10,36,10)
        for y in range(4,36,7):
            path([(0,y,52),(80,y,-4)],steel,1)
    else:
        box(0,0,0,55,42,26)

    xx = [x for vertices,*_ in paths for x,y in vertices]
    yy = [y for vertices,*_ in paths for x,y in vertices]
    scale = min(151/(max(xx)-min(xx)), (height-20)/(max(yy)-min(yy)))
    cx = 131 - scale*(max(xx)+min(xx))/2
    cy = top - height/2 - scale*(max(yy)+min(yy))/2
    yield f"q 1 J 1 j 0.86 0.85 0.82 RG .5 w 220 {top-10} m 220 {top-height+10} l S".encode()
    for vertices, color, width, fill, closed in paths:
        line = " ".join(f"{cx+x*scale:.2f} {cy+y*scale:.2f} {'l' if i else 'm'}" for i,(x,y) in enumerate(vertices))
        paint = f"{fill} rg h B" if fill else "h S" if closed else "S"
        yield f"{color} RG {width} w {line} {paint}".encode()
    yield b"Q"


def location_drawing(top, height_pt, kind, letters, numbers, rows, cols, points):
    label = CONCRETE_ELEMENTS.get(kind, CONCRETE_ELEMENTS["otro"])[0]
    yield from element_perspective(kind, top, height_pt)
    yield pdf_text(232, top-14, f"Vista en planta  /  {label}", 10, "F2", PLAN_INK)
    yield pdf_text(440, top-14, "Esquema sin escala", 9, "F1", PLAN_INK)
    if not letters and not numbers:
        yield pdf_text(232, top-65, "Ubicación pendiente de registro.")
        return

    def positions(keys, center, step):
        return {key: round(center + (i-(len(keys)-1)/2)*step) for i,key in enumerate(keys)}

    xs = positions(numbers, 387, min(136, 247/max(1, len(numbers)-1)))
    ys = positions(letters, top-height_pt//2-9, -min(68, 82/max(1, len(letters)-1)))
    left, right = min(xs.values(), default=284)-27, max(xs.values(), default=488)+27
    high, low = max(ys.values(), default=top-61)+23, min(ys.values(), default=top-height_pt+40)-18
    line = kind in ("viga", "muro", "pantalla", "cimentacion", "columna_pantalla")
    caption = "Cruces seleccionados" if points else "Ejes seleccionados"
    yield b"q"
    if rows and cols:
        x, y = xs[min(cols)], ys[max(rows)]
        width, height = xs[max(cols)]-x, ys[min(rows)]-y
        if width and height:
            caption = "Área de fundida" if kind == "placa" else "Sector de referencia"
            yield f"q 1 0.94 0.85 rg {PLAN_ORANGE} RG 1 w {x} {y} {width} {height} re B".encode()
            if kind == "placa":
                yield f"{x} {y} {width} {height} re W n 0.95 0.70 0.45 RG 0.45 w".encode()
                for offset in range(-height, width, 8):
                    yield f"{x+offset} {y} m {x+offset+height} {y+height} l S".encode()
            yield b"Q"
        elif line and (width or height):
            caption = "Tramo de fundida"
            thick = 6 if kind == "viga" else 9
            yield f"q {PLAN_ORANGE} RG {thick} w {x} {y} m {x+width} {y+height} l S".encode()
            yield f"1 0.79 0.51 RG {thick-2} w {x} {y} m {x+width} {y+height} l S Q".encode()
        elif not width and not height and not points:
            points = {(min(rows), min(cols))}
            caption = "Ubicación del elemento"

    def bubble(x, y, text, active):
        color = PLAN_ORANGE if active else PLAN_INK
        yield f"q 1 g {color} RG 0.9 w {plan_circle(x,y,8)} B Q".encode()
        yield pdf_text(x-len(text)*2.35, y-3, text, 8, "F2", color)

    for coordinates, selected, vertical in ((xs,cols,True), (ys,rows,False)):
        previous = None
        for key, pos in coordinates.items():
            active = key in selected or any(key == pair[1 if vertical else 0] for pair in points)
            path = f"{pos} {low} m {pos} {high-8} l" if vertical else f"{left+8} {pos} m {right} {pos} l"
            yield f"q {PLAN_INK} RG 0.55 w [8 2 1 2] 0 d {path} S Q".encode()
            yield from bubble(pos if vertical else left, high if vertical else pos,
                              str(key) if vertical else chr(key), active)
            if previous is not None and key-previous > 1:
                mid = (pos+coordinates[previous])//2
                yield pdf_text(mid-4 if vertical else left-4, high-2 if vertical else mid-2, "...", 8)
            previous = key
    for a, n in sorted(points):
        marker = kind if kind in ("zapata", "pilote", "cimentacion", "columna_pantalla", "escalera") else "columna"
        yield from plan_symbol(marker, xs[n], ys[a])
    if kind == "escalera" and len(rows) == len(cols) == 2:
        yield from plan_symbol(kind, (xs[min(cols)]+xs[max(cols)])//2, (ys[min(rows)]+ys[max(rows)])//2)
    yield b"Q"
    if points and caption in ("Sector de referencia", "Tramo de fundida", "Área de fundida"):
        caption += "   /   Cruces seleccionados"
    yield pdf_text(232, top-height_pt+6, caption, 8, "F2", PLAN_ORANGE)


def checklist_pdf(equipment, identifier, sections, cards=None, matrix_sections=(), executive=False, compact=False, inspection_signature=(), signature_image=None, single_page=False, overview=(), card_statuses=None, resistance_chart=None, diagrams=None, claim=False, inspection_header=None, batch=None):
    cards = cards or {}
    card_statuses = card_statuses or {}
    fundida = identifier is None
    resistance_report = resistance_chart is not None
    report_title = ("Informe de resistencias" if resistance_report else "Informe ejecutivo de obra" if executive else
                    "Informe diario de fundida" if fundida else INSPECTION_TITLE)
    if claim: report_title=CLAIM_TITLE
    border = "0.79 0.58 0.37"
    heading = "1 0.89 0.74"
    alternate = "1 0.97 0.92"
    photo_pages = {}
    photo_links = {}
    pages = []
    commands = []
    y = 0

    def start_page():
        nonlocal commands, y
        if pages and fundida and (not executive or resistance_report):
            commands = [
                b"1 1 1 rg 0 0 595 842 re f",
                b"1 0.94 0.84 rg 0 798 595 44 re f",
                b"0.95 0.49 0.04 rg 0 838 595 4 re f",
                pdf_text(40, 821, report_title, 12, "F2"),
                pdf_text(40, 806, equipment, 8),
                b"q 96 0 0 29 459 804 cm /CRLogo Do Q",
            ]
            pages.append(commands)
            y = 783
            return
        commands = [
            b"1 1 1 rg 0 0 595 842 re f",
            b"1 0.94 0.84 rg 0 736 595 106 re f",
            b"0.95 0.49 0.04 rg 0 837 595 5 re f",
            *([pdf_text(463, 824, "CONTROL DE CALIDAD", 8, "F2", "0.48 0.22 0.03"), pdf_text(462, 810, inspection_header["Formato"], 11, "F2")] if inspection_header and "Formato" in inspection_header else []),
            *([pdf_text(40, 742, ("Obra · " + inspection_header["Proyecto / obra"])[:64], 9, "F2")] if inspection_header and "Proyecto / obra" in inspection_header else []),
            pdf_text(40, 812, "GESTIÓN DE OBRA", 10, "F2", "0.48 0.22 0.03"),
            pdf_text(40, 783, report_title, 16 if claim else 23, "F2", "0.27 0.13 0.03"),
            pdf_text(40, 758, equipment, 12, "F1", "0.27 0.13 0.03"),
            *([pdf_text(40, 743, f"Responsable técnico: {FUNDIDA_ENGINEER}", 9, "F1", "0.48 0.22 0.03")] if fundida and not executive else []),
            pdf_text(250 if inspection_header and "Formato" in inspection_header else 359, 810, "CONCRETO" if resistance_report else "OBRA" if executive else "CONCRETO" if fundida else f"REGISTRO {identifier:05d}", 9, "F2", "0.27 0.13 0.03"),
            f"q 120 0 0 {120 * LOCONSTRUIMOS_LOGO_SIZE[1] / LOCONSTRUIMOS_LOGO_SIZE[0]:.2f} 435 761 cm /CRLogo Do Q".encode(),
        ]
        pages.append(commands)
        y = 713

    def section_header(title, continued=False):
        nonlocal y
        commands.append(f"{heading} rg 40 {y - 22} 515 23 re f".encode())
        label = f"{title} (continuación)" if continued else title
        commands.append(pdf_text(48, y - 15, label, 11, "F2"))
        y -= 24
        if compact:
            return
        headers = ((48, "DATO"), (238, "DETALLE")) if fundida else ((48, "PUNTO DE CONTROL"), (238, "ESTADO"), (348, "DETALLE / OBSERVACIONES"))
        for x, label in headers:
            commands.append(pdf_text(x, y - 12, label, 7, "F2", "0.48 0.22 0.03"))
        y -= 19

    def narrative_header(title, continued=False):
        nonlocal y
        label = f"{title} (continuación)" if continued else title
        commands.append(f"{heading} rg 40 {y - 22} 515 23 re f".encode())
        commands.append(pdf_text(48, y - 15, label, 11, "F2"))
        y -= 39

    def add_page_image(photo, x, bottom, max_width, max_height, signature=False):
        _, width, height, _ = photo
        scale = min(max_width / width, max_height / height)
        drawn_w, drawn_h = width * scale, height * scale
        images = photo_pages.setdefault(len(pages), [])
        name = f"Img{len(images) + 1}"
        images.append((name, photo))
        blend = "/SignatureBlend gs " if signature else ""
        commands.append(f"q {blend}{drawn_w:.2f} 0 0 {drawn_h:.2f} "
                        f"{x + (max_width-drawn_w)/2:.2f} {bottom:.2f} cm /{name} Do Q".encode())

        return x + (max_width-drawn_w)/2, bottom, drawn_w, drawn_h

    def draw_evidence(photos, height, mark, measured, status):
        nonlocal y
        commands.append(f"{alternate} rg 40 {y-height} 515 {height} re f".encode())
        for index, (label, photo, href) in enumerate(photos):
            column_width = 515 / len(photos)
            x, top, cell_height = 40 + index * column_width, y, height
            if len(photos) == 4:
                column_width, cell_height = 515 / 2, height / 2
                x, top = 40 + (index % 2) * column_width, y - (index // 2) * cell_height
            elif stack_secondary(photos):
                if index == 0:
                    column_width = 312
                else:
                    column_width, cell_height = 203, height / 2
                    x, top = 352, y - (index - 1) * cell_height
            line, caption = mark.get(label, (None,"")) if isinstance(mark,dict) else ((mark,measured) if label == "Foto de asentamiento" else (None,""))
            heading_text = label if not caption or label=="Foto de asentamiento" else label.replace("Extensión · ","") + " · " + caption
            commands.append(pdf_text(x + 9, top - 14, heading_text, 9, "F2"))
            image_height = min(cell_height - 27, (column_width - 16) * photo[2] / photo[1])
            base = top - cell_height + 7 + (cell_height - 27 - image_height) / 2
            left, bottom, w, h = add_page_image(photo, x + 8, base, column_width - 16, cell_height - 27)
            if href:
                photo_links.setdefault(len(pages), []).append((left, bottom, left+w, bottom+h, href))
                commands.append(pdf_text(x + column_width - 46, top - 14, "Ampliar", 8, "F2", PLAN_ORANGE))
                photo_links[len(pages)].append((x+column_width-49, top-18, x+column_width-4, top-3, href))
            if line:
                a, b, c, d = [int(n)/10000 for n in line.split(",")]
                x1, x2 = left + a*w, left + c*w
                y1, y2 = bottom + (1-b)*h, bottom + (1-d)*h
                path = (f"{x1:.2f} {y1:.2f} m {x2:.2f} {y2:.2f} l "
                        f"{x1-4:.2f} {y1:.2f} m {x1+4:.2f} {y1:.2f} l "
                        f"{x2-4:.2f} {y2:.2f} m {x2+4:.2f} {y2:.2f} l S")
                commands.append(f"q 1 J 1 G 3.5 w {path} 0 G 1.4 w {path} Q".encode())
                mid = (x1+x2)/2
                tx = mid + 7 if mid < left+w/2 else mid-53
                tx = max(x+5, min(tx, x+column_width-51))
                ty = max(bottom, min((y1+y2)/2-8, bottom+h-16))
                commands.append(f"q 1 g {tx:.2f} {ty:.2f} 46 16 re f Q".encode())
                commands.append(pdf_text(round(tx+4, 2), round(ty+4, 2), caption.replace("″", '"'), 8 if caption.endswith(" cm") else 11, "F2", color_for_result(status)))
        y -= height

    def stack_secondary(photos):
        return len(photos) == 3 and all(image[1] >= image[2] for _, image, _ in photos[1:])

    def evidence_height(photos):
        if not photos:
            return 0
        if len(photos) == 4:
            return 390
        if stack_secondary(photos):
            return 310
        available_width = 515 / len(photos) - 16
        tallest = max(available_width * image[2] / image[1] for _, image, _ in photos)
        return min((310, 245, 210)[len(photos)-1], round(tallest) + 27)

    def draw_overview():
        nonlocal y
        if not overview:
            return
        width = 515 / len(overview)
        commands.append(f"{heading} rg 40 {y-18} 515 18 re f".encode())
        for index, (label, amount) in enumerate(overview):
            x = round(48+index*width)
            commands.append(pdf_text(x,y-12,label,9,"F2"))
            color = "0.72 0.10 0.06" if label=="Fuera del intervalo" and amount else "0.18 0.17 0.15"
            commands.append(pdf_text(x,y-34,str(amount),12,"F2",color))
        commands.append(f"{border} RG 40 {y-40} m 555 {y-40} l S".encode())
        y -= 46

    def draw_resistance_chart():
        nonlocal y
        points, last_age, target = resistance_chart
        if not points:
            commands.append(pdf_text(48, y-14, "Curva de evolución pendiente de resultados.", 10, "F2"))
            y -= 28
            return
        chart_top, base = y - 41, y - 167
        left, right = 76, 533
        maximum = max([Decimal(5), target or Decimal(0), *(value for _, value in points)])
        ceiling = ((int(maximum) + 5) // 5) * 5
        def x(age):
            return left + (right - left) * age / last_age

        def point_y(value):
            return base + (chart_top - base) * float(value / ceiling)

        commands.append(f"{alternate} rg 40 {y-208} 515 208 re f".encode())
        commands.append(pdf_text(50, y-16, "Curva de evolución de resistencia", 12, "F2"))
        commands.append(pdf_text(50, y-31, "Resistencia (MPa)", 8))
        for tick in range(6):
            value = ceiling * tick // 5
            plot_y = point_y(Decimal(value))
            commands.append(f"{border} RG 0.35 w {left} {plot_y:.2f} m {right} {plot_y:.2f} l S".encode())
            commands.append(pdf_text(48, f"{plot_y-2:.2f}", str(value), 8))
        for age in (0, *(age for age in STRENGTH_AGES if age <= last_age)):
            label_y = base - (20 if age == 1 else 11)
            commands.append(pdf_text(f"{x(age)-3:.2f}", label_y, str(age), 8))
        if target:
            plot_y = point_y(target)
            commands.append(f"0.42 0.36 0.31 RG [3 3] 0 d {left} {plot_y:.2f} m {right} {plot_y:.2f} l S [] 0 d".encode())
            commands.append(pdf_text(286, y-30, f"Objetivo: {target} MPa", 8, "F2"))
        x_prev, y_prev = x(0), point_y(Decimal(0))
        for age, value in points:
            plot_x, plot_y = x(age), point_y(value)
            commands.append(f"0.72 0.32 0.03 RG 1.65 w {x_prev:.2f} {y_prev:.2f} m {plot_x:.2f} {plot_y:.2f} l S".encode())
            commands.append(f"0.72 0.32 0.03 rg {plot_x-2:.2f} {plot_y-2:.2f} 4 4 re f".encode())
            x_prev, y_prev = plot_x, plot_y
        commands.append(pdf_text(50, y-197, "El origen 0 es gráfico. Los marcadores corresponden a resultados disponibles.", 8))
        commands.append(pdf_text(487, y-197, "Edad (días)", 8))
        commands.append(b"1 w")
        y -= 221

    def split_report_lines(value, width):
        return [line for paragraph in value.splitlines() or [""]
                for line in wrap(paragraph, width) or [""]]

    def draw_daily_text():
        nonlocal y
        ink = "0.16 0.17 0.18"
        accent = "0.66 0.26 0.02"
        def lines(text):
            # Conservative Helvetica advance estimates in thousandths of an em.
            line, width = "", 0
            for word in text.replace("″", '"').split():
                size = sum(950 if c in "WMwm@%&" else 740 if c.isupper() else
                           300 if c in "il.,:'!" else 590 for c in word)
                if line and width+size+280 > 48300:
                    yield line
                    line, width = "", 0
                while size > 48300:
                    yield word[:50]
                    word = word[50:]
                    size = len(word)*950
                line = (line+" "+word).strip()
                width += size+280
            if line:
                yield line

        def room(height):
            nonlocal y
            if y-height < 62:
                start_page()
                commands.append(pdf_text(42,y-10,title+"  /  continuación",9,"F2",accent))
                y -= 21

        bare = {"Jornada","Objeto","Criterio de evaluación","Alcance de los resultados","Base de evaluación",
                "Cobertura de la evaluación","Concepto de consistencia","Interpretación","Interpretación y seguimiento",
                "Consistencia del concreto fresco","Revisión de la jornada","Resultados por diseño y método",
                "Identificación de la fundida","Trazabilidad de la mezcla","Resultado del control de consistencia"}
        for title, rows in sections:
            status,metric,measured,mark = card_statuses.get(title,("", "", "", None))
            photos = cards.get(title,[])
            height = evidence_height(photos)
            panels = location_panels(diagrams[title]) if diagrams and title in diagrams else []
            panel_size = 145 if len(panels)==1 and len(panels[0][1])<=1 else PLAN_HEIGHT
            minimum = 85 + (height+24 if photos else 0) + (panel_size if panels else 0)
            if title=="Seguimiento y cierre":
                minimum += 115
            if y-minimum<62:
                start_page()
            commands.append(pdf_text(42,y-15,title,12,"F2",accent))
            y -= 24
            if status:
                value = measured.replace("″", '"')
                alert = "ALERTA · " if status=="Fuera del intervalo" else ""
                commands.append(pdf_text(42,y-11,f"{metric} · {value}    /    {alert}{status}",10,"F2",color_for_result(status)))
                y -= 19
            for panel in panels:
                room(panel_size)
                commands.extend(location_drawing(y,panel_size,*panel))
                y -= panel_size+5
            if photos:
                room(height)
                draw_evidence(photos,height,mark,measured,status)
                y -= 5
            for idx,(label,_,value) in enumerate(rows):
                text = value if label in bare else f"{label}: {value}"
                paragraph = [line for part in text.splitlines() for line in lines(part)]
                reserve = 110 if title=="Seguimiento y cierre" and idx==len(rows)-1 else 0
                if len(paragraph)<=8:
                    room(len(paragraph)*14+reserve)
                for i,line in enumerate(paragraph):
                    left = len(paragraph)-i
                    room(min(3,left)*14+(reserve if left<=3 else 0))
                    commands.append(pdf_text(42,y-10,line,10,"F1",ink))
                    y -= 14
                y -= 5
            y -= 5

    def draw_fundida_sections():
        nonlocal y
        bottom, page_top = 62, 783
        title_height, leading, row_padding = 19, 11, 5
        for index, (title, rows) in enumerate(sections):
            if claim and title.startswith("04 ·"):
                if y<395:start_page()
                draw_resistance_chart()
            photos = cards.get(title, [])
            photo_height = evidence_height(photos)
            status, metric, measured, mark = card_statuses.get(title, ("", "", "", None))
            badge_height = 15 if status else 0
            block_header = title_height + badge_height
            wrapped = [(split_report_lines(label, 29), split_report_lines(value, 71))
                       for label, _, value in rows]
            row_heights = [row_padding + leading * max(len(label), len(value)) for label, value in wrapped]
            panels = location_panels(diagrams[title]) if diagrams and title in diagrams else []
            panel_height = PLAN_HEIGHT
            if len(panels) == 1:
                _, letters, numbers, _, _, _ = panels[0]
                if len(letters) <= 1:
                    panel_height = 145
            height = block_header + photo_height + sum(row_heights) + panel_height * len(panels)
            opening_rows = sum(min(size, 38) for size in row_heights[:2])
            minimum = block_header + photo_height + opening_rows + (panel_height if panels else 0)
            next_is_sample = index + 1 < len(sections) and sections[index + 1][0] in cards
            if title not in cards and next_is_sample and height <= 160:
                # Reserve the sector description and the beginning of its first sample together.
                next_title = sections[index + 1][0]
                minimum = height + 5 + title_height + 15 + evidence_height(cards[next_title]) + 38
            available = y - bottom
            keep_whole = height <= page_top - bottom and (panels or available < 145)
            if index and available < (max(minimum, height) if keep_whole else minimum):
                start_page()

            def open_block(continued=False):
                nonlocal y
                top = y
                commands.append(f"{heading} rg 40 {y-title_height} 515 {title_height} re f".encode())
                commands.append(pdf_text(48, y-13, title + (" (continuación)" if continued else ""), 10, "F2"))
                if status:
                    commands.append(pdf_text(360, y-13, metric + " medido" if metric == "Asentamiento" else "Expansión medida", 9, "F2"))
                    # Helvetica WinAnsi uses the straight inch mark.
                    value = measured.replace("″", '"')
                    color = color_for_result(status)
                    commands.append(pdf_text(470, y-14, value, 13, "F2", color))
                y -= title_height
                if status:
                    badge = "ALERTA · FUERA DEL INTERVALO DE TOLERANCIA" if status == "Fuera del intervalo" else status.upper()
                    commands.append(f"{alternate} rg 40 {y-badge_height} 515 {badge_height} re f".encode())
                    commands.append(pdf_text(48, y-11, badge, 8, "F2", color if status == "Fuera del intervalo" else "0.32 0.21 0.12"))
                    y -= badge_height
                return top

            def close_block(top):
                commands.append(f"{border} RG 0.55 w 40 {y} 515 {top-y} re S 1 w".encode())

            top = open_block()
            for panel in panels:
                if y - bottom < panel_height:
                    close_block(top)
                    start_page()
                    top = open_block(continued=True)
                commands.extend(location_drawing(y, panel_height, *panel))
                y -= panel_height
            if photos:
                draw_evidence(photos, photo_height, mark, measured, status)
            for position, (label, value) in enumerate(wrapped):
                offset = 0
                total = max(len(label), len(value))
                while offset < total:
                    remaining = (int(y - bottom) - row_padding) // leading
                    count = total - offset
                    full_row_fits_page = row_padding + count * leading <= page_top - bottom - block_header
                    if remaining < 1 or (count > remaining and full_row_fits_page and not offset):
                        close_block(top)
                        start_page()
                        top = open_block(continued=True)
                        remaining = (int(y - bottom) - row_padding) // leading
                    count = min(count, remaining)
                    row_height = row_padding + count * leading
                    if position % 2 == 0:
                        commands.append(f"{alternate} rg 40 {y-row_height} 515 {row_height} re f".encode())
                    commands.append(f"{border} RG 0.35 w 40 {y} m 555 {y} l S 1 w".encode())
                    for x, lines, font in ((48, label, "F2"), (196, value, "F1")):
                        for i, line in enumerate(lines[offset:offset + count]):
                            commands.append(pdf_text(x, y - 10 - i * leading, line, 9, font))
                    y -= row_height
                    offset += count
            close_block(top)
            y -= 5

    matrix_edges = (40, 72, 250, 280, 310, 362, 555)

    def checklist_grid(title, continued=False):
        nonlocal y
        text = title + (" (continuación)" if continued else "")
        commands.append(f"{heading} rg 40 {y - 20} 515 21 re f".encode())
        commands.append(pdf_text(47, y - 14, text, 10, "F2"))
        y -= 20
        commands.append(f"{alternate} rg 40 {y - 28} 515 28 re f".encode())
        for x, label in ((46, "N.º"), (79, "COMPONENTE / CONDICIÓN A REVISAR"),
                         (315, "NO APLICA"), (368, "OBSERVACIONES")):
            commands.append(pdf_text(x, y - 17, label, 7, "F2"))
        commands.append(pdf_text(263, y - 10, "CUMPLE", 7, "F2"))
        commands.append(pdf_text(261, y - 23, "SÍ", 7, "F2"))
        commands.append(pdf_text(290, y - 23, "NO", 7, "F2"))
        draw_grid(y, 28, compliance_header=True)
        y -= 28

    def draw_grid(top, height, compliance_header=False):
        commands.append(f"{border} RG 0.45 w 40 {top-height} 515 {height} re S".encode())
        for x in matrix_edges[1:-1]:
            line_top = top - 14 if compliance_header and x == 280 else top
            commands.append(f"{x} {line_top} m {x} {top-height} l S".encode())
        if compliance_header:
            commands.append(f"250 {top-14} m 310 {top-14} l S".encode())
        commands.append(b"1 w")

    def checklist_matrix(title, rows):
        nonlocal y
        if not single_page and y < 136:
            start_page()
        checklist_grid(title)
        for label, state, observation in rows:
            number, _, component = label.partition(". ")
            mark = {"Conforme": 265, "Novedad": 295, "Crítico": 295, "No aplica": 334}.get(state)
            if state in ("Crítico", "Sin verificar"):
                observation = f"{state}. {observation}".strip()
            columns = [
                wrap(component, 38 if compact else 30) or [component],
                [line for paragraph in observation.splitlines() for line in (wrap(paragraph, 33) or [""])] or [""],
            ]
            for offset in range(0, max(map(len, columns)), 20):
                chunk = [col[offset:offset + 20] for col in columns]
                height = max(18, max(map(len, chunk)) * 10 + 6) if compact else max(20, max(map(len, chunk)) * 10 + 8)
                if not single_page and y - height < 61:
                    start_page()
                    checklist_grid(title, continued=True)
                draw_grid(y, height)
                if not offset:
                    commands.append(pdf_text(47, y - 13, number, 8))
                    if mark:
                        commands.append(pdf_text(mark - 2, y - 13, "X", 9, "F2",
                                                 "0.58 0.12 0.10" if state == "Crítico" else "0.27 0.13 0.03"))
                for x, lines in zip((79, 368), chunk):
                    for index, line in enumerate(lines):
                        commands.append(pdf_text(x, y - 13 - index * 10, line, 8))
                y -= height
        y -= 12

    start_page()
    header_length = len(commands)
    if resistance_report:
        if not claim:draw_resistance_chart()
        draw_fundida_sections()
    elif fundida and not executive:
        draw_overview()
        draw_daily_text()
    elif fundida:
        for title, rows in sections:
            if y < 116:
                start_page()
            narrative_header(title)
            for label, _, value in rows:
                if y < 85:
                    start_page()
                    narrative_header(title, continued=True)
                commands.append(pdf_text(48, y, label, 10, "F2"))
                y -= 15
                for line in split_report_lines(value, 58):
                    if y < 62:
                        start_page()
                        narrative_header(title, continued=True)
                    commands.append(pdf_text(48, y, line, 10))
                    y -= 14
                y -= 9
            y -= 5
    else:
        for title, rows in sections:
            if title in matrix_sections:
                checklist_matrix(title, rows)
                continue
            for index, row in enumerate(rows):
                widths = (21, 35) if fundida else (21, 12, 23)
                values = (row[0], row[2]) if fundida else row
                cols = [
                    [line for paragraph in value.splitlines() or [""] for line in (wrap(paragraph, width) or [""])]
                    for value, width in zip(values, widths)
                ]
                for offset in range(0, max(map(len, cols)), 20):
                    chunk = [col[offset:offset + 20] for col in cols]
                    row_height = max(20 if compact else 28, max(map(len, chunk)) * 12 + (6 if compact else 12))
                    first_row = index == 0 and offset == 0
                    if not single_page and y - row_height - ((24 if compact else 43) if first_row else 0) < 61:
                        start_page()
                        section_header(title, continued=not first_row)
                    elif first_row:
                        section_header(title)
                    if index % 2 == 0:
                        commands.append(f"{alternate} rg 40 {y - row_height} 515 {row_height} re f".encode())
                    columns = ((48, "F2"), (238, "F1")) if fundida else ((48, "F2"), (238, "F2"), (348, "F1"))
                    for (x, font), lines in zip(columns, chunk):
                        for line_number, line in enumerate(lines):
                            commands.append(pdf_text(x, y - 13 - line_number * 12, line, 9, font))
                    y -= row_height
                    commands.append(f"{border} RG 40 {y} m 555 {y} l S".encode())
            y -= 8 if compact else 14

    if fundida:
        signature_space = 107 if signature_image else 86
        if y - signature_space < 62:
            start_page()
        commands.append(pdf_text(48, y - 12, "Responsable de la sustentación y entrega", 10, "F2"))
        baseline = y - (45 if signature_image else 24)
        if signature_image:
            add_page_image(signature_image, 48, baseline + 2, 106, 25, signature=True)
        commands.extend([
            f"{border} RG 48 {baseline} m 310 {baseline} l S".encode(),
            pdf_text(48, baseline-9, "Firma", 8),
        ])
        for index, line in enumerate(REPORT_SIGNER_LINES):
            commands.append(pdf_text(48, baseline - 22 - index * 12, line,
                                     10 if index == 0 else 9, "F2" if index in (0, 3) else "F1"))

    if inspection_signature:
        signature, *fields = inspection_signature
        details = [line for label, value in fields for line in wrap(f"{label}: {value}", 94)]
        signature_space = 51 if signature_image else 25
        height = signature_space + 16 + 12 * len(details)
        if not single_page and y - height < 61:
            start_page()
        x = 48
        baseline = y - signature_space
        if signature_image:
            _, image_width, image_height, _ = signature_image
            scale = min(125 / image_width, 48 / image_height)
            width, drawn_height = image_width * scale, image_height * scale
            photo_pages.setdefault(len(pages), []).append(("FirmaAdmin", signature_image))
            commands.append(f"q /SignatureBlend gs {width:.2f} 0 0 {drawn_height:.2f} {x} {baseline+3:.2f} cm /FirmaAdmin Do Q".encode())
        else:
            commands.append(pdf_text(x, baseline + 7, signature[1], 8))
        commands.append(f"{border} RG {x} {baseline} m {x+225} {baseline} l S".encode())
        commands.append(pdf_text(x, baseline - 10, "Firma", 7))
        for number, line in enumerate(details):
            commands.append(pdf_text(x, baseline - 24 - 12 * number, line, 9, "F2" if number == 0 else "F1"))
        y -= height

    if single_page and y < 61:
        scale = (713 - 61) / (713 - y)
        commands[header_length:header_length] = [
            f"q {scale:.6f} 0 0 {scale:.6f} {297.5*(1-scale):.6f} {713*(1-scale):.6f} cm".encode()
        ]
        commands.append(b"Q")

    if batch is not None:
        batch.append((pages,photo_pages))
        return
    return assemble_pdf(pages, photo_pages, photo_links, resistance_report, executive, fundida, signature_image, border)


def assemble_pdf(pages, photo_pages, photo_links, resistance_report, executive, fundida, signature_image, border):
    objects = [
        b"<< /Type /Catalog /Pages 2 0 R >>",
        b"",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>",
    ]
    logo = BRAND_JPEG
    logo_width, logo_height = LOCONSTRUIMOS_LOGO_SIZE
    logo_id = len(objects) + 1
    logo_header = (f"<< /Type /XObject /Subtype /Image /Width {logo_width} /Height {logo_height} "
                   f"/ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length {len(logo)} >>")
    objects.append(logo_header.encode() + b"\nstream\n" + logo + b"\nendstream")
    page_ids = []
    for page_number, commands in enumerate(pages, 1):
        commands.append(f"{border} RG 40 49 m 555 49 l S".encode())
        commands.append(pdf_text(40, 34, "Gestión de Obra · Seguimiento de resistencias" if resistance_report else "Gestión de Obra · Seguimiento ejecutivo" if executive else "Gestión de Obra · Control de concreto" if fundida else "Gestión de Obra · Registro de equipos", 8))
        commands.append(pdf_text(483, 34, f"Página {page_number} / {len(pages)}", 8))
        stream = compress(b"\n".join(commands), level=9)
        refs = [f"/CRLogo {logo_id} 0 R"]
        if page_number in photo_pages:
            for name, (data, width, height, channels) in photo_pages[page_number]:
                refs.append(f"/{name} {len(objects) + 1} 0 R")
                color = "/DeviceGray" if channels == 1 else "/DeviceRGB"
                image_header = (f"<< /Type /XObject /Subtype /Image /Width {width} /Height {height} "
                                f"/ColorSpace {color} /BitsPerComponent 8 /Interpolate true /Filter /DCTDecode /Length {len(data)} >>")
                objects.append(image_header.encode() + b"\nstream\n" + data + b"\nendstream")
        xobjects = f"/XObject << {' '.join(refs)} >>"
        transparency = "/ExtGState << /SignatureBlend << /BM /Multiply >> >>" if signature_image else ""
        links = []
        for x1, y1, x2, y2, url in photo_links.get(page_number, []):
            uri = url.encode("utf-8").hex()
            links.append(f"<< /Type /Annot /Subtype /Link /Rect [{x1:.2f} {y1:.2f} {x2:.2f} {y2:.2f}] "
                         f"/Border [0 0 0] /A << /S /URI /URI <{uri}> >> >>")
        annotations = f"/Annots [{' '.join(links)}]" if links else ""
        page_id = len(objects) + 1
        page_ids.append(f"{page_id} 0 R")
        objects.append(
            f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 595 842] {annotations} "
            f"/Resources << /Font << /F1 3 0 R /F2 4 0 R >> {xobjects} {transparency} >> /Contents {page_id + 1} 0 R >>".encode()
        )
        objects.append(f"<< /Length {len(stream)} /Filter /FlateDecode >>\nstream\n".encode() + stream + b"\nendstream")
    objects[1] = f"<< /Type /Pages /Kids [{' '.join(page_ids)}] /Count {len(page_ids)} >>".encode()
    output = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
    offsets = [0]
    for i, obj in enumerate(objects, 1):
        offsets.append(len(output))
        output.extend(f"{i} 0 obj\n".encode() + obj + b"\nendobj\n")
    start = len(output)
    output.extend(f"xref\n0 {len(offsets)}\n0000000000 65535 f \n".encode())
    for offset in offsets[1:]:
        output.extend(f"{offset:010d} 00000 n \n".encode())
    output.extend(f"trailer\n<< /Root 1 0 R /Size {len(offsets)} >>\nstartxref\n{start}\n%%EOF\n".encode())
    return bytes(output)


def init_equipment():
    with connect(EQUIPMENT_DB) as db:
        db.execute("""
            CREATE TABLE IF NOT EXISTS inspections (
                id INTEGER PRIMARY KEY, equipment TEXT NOT NULL,
                reviewed_at TEXT NOT NULL, username TEXT NOT NULL,
                answers TEXT NOT NULL, notes TEXT NOT NULL, severity INTEGER NOT NULL,
                action TEXT, closed_by TEXT, closed_at TEXT
            )
        """)
        columns = {column[1] for column in db.execute("PRAGMA table_info(inspections)")}
        for column in ("operator_name", "operator_id", "operator_job", "signed_at", "signature_photo", "pre_data"):
            if column not in columns:
                db.execute(f"ALTER TABLE inspections ADD COLUMN {column} TEXT NOT NULL DEFAULT ''")
        db.execute("""CREATE TABLE IF NOT EXISTS inspection_audit (
            id INTEGER PRIMARY KEY, original_id INTEGER, event TEXT, actor TEXT,
            at_time TEXT, reason TEXT, snapshot TEXT)""")
        db.execute("CREATE TABLE IF NOT EXISTS inspection_requests (username TEXT, request_id TEXT, PRIMARY KEY(username,request_id))")
        db.execute("CREATE INDEX IF NOT EXISTS inspection_days ON inspections(reviewed_at,id)")
        db.execute("CREATE INDEX IF NOT EXISTS equipment_history ON inspections(equipment, id)")


def local_timestamp():
    return datetime.now(timezone(timedelta(hours=-5))).strftime("%Y-%m-%d %H:%M:%S")


def inspection_answers(form, items):
    answers = []
    severity = 0
    for i, (_, label, safety_related, optional) in enumerate(equipment_points(items)):
        state = form.get(f"item{i}", [""])[0]
        if state not in CHECK_STATES:
            raise ValueError("Selecciona un estado para cada punto del checklist.")
        if state == "issue" and safety_related:
            state = "critical"
        level = {"ok": 0, "na": 0, "pending": 1, "issue": 2, "critical": 3}[state]
        severity = max(severity, 1 if state == "na" and not optional else level)
        observation = form.get(f"obs{i}", [""])[0].strip()
        if len(observation) > 600:
            raise ValueError("Cada observación admite hasta 600 caracteres.")
        if state == "na" and not observation:
            raise ValueError(f"Indica por qué no aplica: {label}.")
        if state in ("issue", "critical") and not observation:
            raise ValueError(f"Describe el hallazgo en {label}.")
        answers.append((label, state, observation))
    notes = form.get("novedades", [""])[0].strip()
    if len(notes) > 2000:
        raise ValueError("Las novedades admiten hasta 2.000 caracteres.")
    return answers, severity, notes


def save_inspection(key, form, username):
    _, items = EQUIPMENT[key]
    base_fields = {"Proyecto / obra": WORK_SITE}
    if key == "domat":
        base_fields["Formato"] = inspection_code(key)
    metadata = json.dumps(dict(fields=base_fields, groups=[g for g,*_ in equipment_points(items)]))
    if key in HAND_CATALOG:
        if form.get("herramienta",[""])[0] not in HAND_CATALOG[key]:
            raise ValueError("Selecciona una herramienta del oficio asignado.")
        fields_data = {"Proyecto / obra": WORK_SITE}
        for field, title in (("herramienta","Herramienta"),("inventario","Identificación"),("frente","Frente")):
            value = form.get(field, [""])[0].strip()
            if len(value)>80 or (field != "frente" and not value):
                raise ValueError(f"Revisa el campo {title}. Máximo 80 caracteres.")
            fields_data[title]=value
        metadata=json.dumps(dict(fields=fields_data,groups=[g for g,*_ in equipment_points(items)]))
    if key in PRE_FORMATS:
        code, fields = PRE_FORMATS[key]
        fields_data = {"Formato": code + " · V01"}
        for idx, field in enumerate(fields):
            value = WORK_SITE if idx == 0 else form.get(f"pre{idx}", [""])[0].strip()
            if len(value) > 120 or (idx == 0 and not value):
                raise ValueError(f"Revisa el campo {field}. Máximo 120 caracteres.")
            fields_data[field] = value
        if key == "torre-grua":
            if form.get("declaracion") != ["si"]:
                raise ValueError("Confirma la declaración de seguridad antes de firmar.")
            fields_data["Declaración SST"] = PRE_NOTES[key][0]
        metadata = json.dumps(dict(fields=fields_data, groups=[g for g,*_ in equipment_points(items)]))
    name, document, job = (form.get(field, [""])[0].strip() for field in ("operador", "identificacion", "cargo"))
    signature_photo = ""
    if username == ADMIN_USERNAME:
        job = ADMIN_INSPECTION_JOB
        encoded = environ.get("OBRA_ADMIN_SIGNATURE_JPEG", "")
        if encoded:
            signature_photo = checked_photo(PHOTO_PREFIX + encoded)
    operator = name, document, job
    if any(not value or len(value) > limit for value, limit in zip(operator, (120, 40, 100))):
        raise ValueError("Completa el nombre, la identificación y el cargo del operador.")
    timestamp = local_timestamp()
    answers, severity, notes = inspection_answers(form, items)
    with connect(EQUIPMENT_DB) as db:
        request = form.get("solicitud", [""])[0]
        if request:
            if not fullmatch(r"[a-zA-Z0-9_-]{20,48}",request):
                raise ValueError("Abre de nuevo el formulario de inspección.")
            if not db.execute("INSERT OR IGNORE INTO inspection_requests VALUES(?,?)",(username,request)).rowcount:
                raise ValueError("Esta inspección ya fue guardada. Consulta el historial.")
        db.execute("""
            INSERT INTO inspections(id,equipment, reviewed_at, username, answers, notes, severity,
                                    operator_name, operator_id, operator_job, signed_at, signature_photo, pre_data)
            VALUES (max(coalesce((SELECT max(id) FROM inspections),0),coalesce((SELECT max(original_id) FROM inspection_audit),0))+1, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        """, (key, timestamp, username, json.dumps(answers, ensure_ascii=False), notes, severity, *operator, timestamp, signature_photo, metadata))


def revise_inspection(key, form, username, action):
    if username != ADMIN_USERNAME or action not in ("editar","eliminar"):
        raise ValueError("Acción restringida.")
    reason = form.get("motivo", [""])[0].strip()
    if not 1 <= len(reason) <= 300:
        raise ValueError("Indica el motivo del cambio.")
    with connect(EQUIPMENT_DB) as db:
        db.execute("BEGIN IMMEDIATE")
        cur = db.execute("SELECT * FROM inspections WHERE id=? AND equipment=?", (form.get("registro",[""])[0],key))
        row = dict(zip([c[0] for c in cur.description],cur.fetchone() or ()))
        if not row or form.get("version") != [json.loads(row["pre_data"] or "{}").get("revision_id","original")]:
            raise ValueError("Actualiza el historial antes de continuar.")
        now = local_timestamp()
        db.execute("INSERT INTO inspection_audit(original_id,event,actor,at_time,reason,snapshot) VALUES(?,?,?,?,?,?)",
                   (row["id"],action,username,now,reason,json.dumps(row)))
        if action == "eliminar":
            db.execute("DELETE FROM inspections WHERE id=?", (row["id"],))
            return
        items = EQUIPMENT[key][1] if row["pre_data"] and not json.loads(row["pre_data"]).get("legacy") else LEGACY_EQUIPMENT[key][1]
        answers, severity, notes = inspection_answers(form,items)
        if [x[0] for x in answers] != [x[0] for x in check_answers(row["answers"])]:
            raise ValueError("El registro usa una plantilla anterior incompatible.")
        data = json.loads(row["pre_data"] or "{}")
        data["revision_id"] = token_urlsafe(16)
        data["revision"] = f"Corrección de admin · {now} · {reason}"
        if "groups" not in data:
            data["legacy"] = True
            data["groups"] = [g for g,*_ in equipment_points(items)]
        data.setdefault("fields",{})["Corrección"] = data["revision"]
        db.execute("""UPDATE inspections SET answers=?,severity=?,notes=?,pre_data=?,signature_photo='',
                      signed_at='',action=NULL,closed_by=NULL,closed_at=NULL WHERE id=?""",
                   (json.dumps(answers),severity,notes,json.dumps(data),row["id"]))


def close_alert(key, form, username):
    identifier = form.get("alerta", [""])[0]
    action = form.get("intervencion", [""])[0].strip()
    if not identifier.isascii() or not identifier.isdecimal() or len(identifier) > 18:
        raise ValueError("Alerta inválida.")
    if not 1 <= len(action) <= 1000:
        raise ValueError("Registra la intervención realizada y la verificación del responsable.")
    with connect(EQUIPMENT_DB) as db:
        updated = db.execute("""
            UPDATE inspections SET action = ?, closed_by = ?, closed_at = ?
            WHERE id = ? AND equipment = ? AND severity = 3 AND closed_at IS NULL
        """, (action, username, local_timestamp(), int(identifier), key))
        if updated.rowcount != 1:
            raise ValueError("La alerta ya se cerró o no corresponde a este equipo.")


def equipment_overview(assigned, tools=False):
    if assigned == "":
        return '<section class="module"><h2>Equipo pendiente de asignación</h2><p>Solicita al administrador que asigne tu máquina en Usuarios antes de diligenciar el preoperacional.</p></section>' 
    cards = []
    with connect(EQUIPMENT_DB) as db:
        for key, (name, _) in EQUIPMENT.items():
            if (key in HAND_CATALOG) != tools:
                continue
            if assigned is not None and key != assigned:
                continue
            latest = db.execute(
                "SELECT severity FROM inspections WHERE equipment = ? ORDER BY id DESC LIMIT 1", (key,)
            ).fetchone()
            active = db.execute(
                "SELECT COUNT(*) FROM inspections WHERE equipment = ? AND severity = 3 AND closed_at IS NULL",
                (key,),
            ).fetchone()[0]
            if active:
                label, style = f"Alertas críticas activas: {active}", "critical"
            elif key in HAND_CATALOG and latest:
                label, style = "Consultar inspecciones por herramienta", "pending"
            elif latest and latest[0] == 3:
                label, style = "Última alerta cerrada", "pending"
            elif latest:
                label, style = INSPECTION_STATES[latest[0]]
            else:
                label, style = "Sin inspecciones", "pending"
            cards.append(
                f'<a class="card interactive-card" data-alert="{str(bool(active)).lower()}" href="/equipos/{key}">'
                f'<span class="card-art">{equipment_icon(key)}</span><strong>{name}</strong>'
                f'<small>{inspection_code(key)}</small>'
                f'<span class="equipment-state {style}">{label}</span>'
                '<span class="card-action">Abrir ficha</span></a>'
            )
    return f"""
<a class="back" href="{EQUIPMENT_HUB}">← Herramienta y equipos</a>
<div id="equipment-controls" class="equipment-controls" role="group" aria-label="Filtrar preoperacionales" hidden>
<button type="button" aria-pressed="true" data-filter="all">Todos</button>
<button type="button" aria-pressed="false" data-filter="alerts">Con alertas críticas</button>
</div>
<nav id="equipment-grid" class="equipment-grid" aria-label="Preoperacionales">{''.join(cards)}</nav>
<p id="equipment-empty" class="equipment-empty" role="status" hidden>No hay alertas críticas activas.</p>
<script>
(() => {{
  const controls = document.getElementById('equipment-controls');
  const buttons = controls.querySelectorAll('[data-filter]');
  const cards = document.querySelectorAll('#equipment-grid [data-alert]');
  const empty = document.getElementById('equipment-empty');
  controls.hidden = cards.length < 2;
  for (const button of buttons) {{
    button.addEventListener('click', () => {{
      const alertsOnly = button.dataset.filter === 'alerts';
      let visible = 0;
      for (const card of cards) {{
        card.hidden = alertsOnly && card.dataset.alert !== 'true';
        if (!card.hidden) visible++;
      }}
      for (const option of buttons) {{
        option.setAttribute('aria-pressed', String(option === button));
      }}
      empty.hidden = visible !== 0;
    }});
  }}
}})();
</script>
"""


def equipment_checklist_table(items, values):
    rows = []
    previous_group = None
    for i, (group, label, critical, _) in enumerate(equipment_points(items)):
        badge = '<small style="color:#ab3900"> · Crítico</small>' if critical and items is not EQUIPMENT["domat"][1] else ""
        selected = values.get(f"item{i}", [""])[0]
        observation = escape(values.get(f"obs{i}", [""])[0])
        if group != previous_group:
            rows.append(f'<tr class="inspection-group"><th colspan="6">{escape(group)}</th></tr>')
            previous_group = group
        def choice(value, caption):
            checked = " checked" if value == selected else ""
            return (f'<input type="radio" name="item{i}" value="{value}" '
                    f'aria-label="{escape(caption + ": " + label, quote=True)}"{checked}'
                    f'{" required" if value == "ok" else ""}>')
        rows.append(
            f'<tr><td>{i + 1}</td><th scope="row">{escape(label)}{badge}</th>'
            f'<td><label class="answer">{choice("ok", "Sí")}<span>Sí</span></label></td><td><label class="answer">{choice("issue", "No")}<span>No</span></label></td>'
            f'<td><label class="answer">{choice("na", "No aplica")}<span>No aplica</span></label></td>'
            f'<td><textarea placeholder="Observaciones" name="obs{i}" rows="1" maxlength="600" aria-label="Observaciones del punto {i + 1}">{observation}</textarea>'
            f'<label class="inspection-pending">{choice("pending", "Sin verificar")} Sin verificar</label></td></tr>'
        )
    return ('<div class="table-wrap inspection-table"><table aria-label="Checklist preoperacional">'
            '<colgroup span="2"></colgroup><colgroup span="2"></colgroup><colgroup span="2"></colgroup>'
            '<thead><tr><th rowspan="2" scope="col">N.º</th><th rowspan="2" scope="col">Condición a revisar</th>'
            '<th colspan="2" scope="colgroup" class="compliance-heading">Cumple</th>'
            '<th rowspan="2" scope="col">No aplica</th><th rowspan="2" scope="col">Observaciones</th></tr>'
            '<tr class="compliance-options"><th scope="col">Sí</th><th scope="col">No</th></tr></thead><tbody>' + "".join(rows) + '</tbody></table></div>')


def equipment_detail(key, token, username, feedback="", error=False, day="", values=None, editing=""):
    name, items = EQUIPMENT[key]
    values = values or {}
    now = local_timestamp()
    def attr(field, default=""):
        return escape(values.get(field, [default])[0], quote=True)
    active, history = [], []
    if username:
        with connect(EQUIPMENT_DB) as db:
            active = db.execute("""
                SELECT id, reviewed_at, notes, answers, pre_data FROM inspections
                WHERE equipment = ? AND severity = 3 AND closed_at IS NULL ORDER BY id DESC
            """, (key,)).fetchall()
            history = db.execute("""
                SELECT id, reviewed_at, username, answers, notes, severity, action, closed_by,
                       closed_at, operator_name, operator_id, operator_job, signed_at, pre_data
                FROM inspections WHERE equipment = ? AND (? = '' OR substr(reviewed_at, 1, 10) = ?)
                ORDER BY reviewed_at DESC, id DESC
            """, (key, day, day)).fetchall()
    token_input = f'<input type="hidden" name="sesion" value="{escape(token, quote=True)}">'
    alerts = []
    for identifier, date, notes, answers, raw_tool in active:
        findings = "".join(
            f'<li>{escape(label)}{": " + escape(obs) if obs else ""}</li>'
            for label, state, obs in check_answers(answers) if state == "critical"
        )
        close_form = ""
        if username == ADMIN_USERNAME:
            close_form = f"""
<form method="post" action="/equipos/{key}/cerrar" class="check-form">
{token_input}<input type="hidden" name="alerta" value="{identifier}">
<label>Intervención realizada y verificación del responsable
<textarea name="intervencion" maxlength="1000" rows="2" required></textarea></label>
<div><button type="submit">Registrar intervención y cerrar alerta</button></div>
</form>"""
        alerts.append(f'<section class="module equipment-alert" role="alert">'
                      f'<h2>Intervención inmediata</h2><p>{escape(date)} {escape(hand_label(raw_tool)) if key in HAND_CATALOG else ""}</p><ul>{findings}</ul>'
                      f'<p class="notes">{escape(notes)}</p>'
                      '<p>Informa al responsable de mantenimiento y sigue el procedimiento de seguridad de la obra.</p>'
                      f'{close_form}</section>')
    grouped_checklist = equipment_checklist_table(items, values)
    extras = instructions = declaration = ""
    if key in HAND_CATALOG:
        options = select_options("herramienta", ((t,t) for t in HAND_CATALOG[key]),attr("herramienta")).replace("<select ", "<select required ")
        extras = f"""
<label>Herramienta{options}</label>
<label>Identificación<input name="inventario" required maxlength="80" placeholder="Código o marca distintiva" value="{attr('inventario')}"></label>
<label>Frente de trabajo<input name="frente" maxlength="80" value="{attr('frente')}"></label>"""
        instructions = "<strong>Registra una herramienta manual sin motor por inspección.</strong> Si detectas una falla, retírala de uso y avisa al responsable."
    if key in PRE_FORMATS:
        code, fields = PRE_FORMATS[key]
        extras = "".join(f'<label>{field}<input name="pre{i}" maxlength="120" value="{attr(f"pre{i}")}" {"required" if i==0 else ""}></label>' for i,field in enumerate(fields) if i)
        instructions = ''
        notes_html = "".join(f"<p>{escape(note)}</p>" for note in PRE_NOTES[key])
        if key == "torre-grua":
            declaration = f'<label><input type="checkbox" name="declaracion" value="si" {"checked" if attr("declaracion")=="si" else ""} required> {escape(PRE_NOTES[key][0])}</label>'
        elif key == "retroexcavadora":
            instructions += notes_html
        else:
            instructions += f"<details><summary>Indicaciones del formato</summary>{notes_html}</details>"
    job_field = (f'<input value="{escape(ADMIN_INSPECTION_JOB, quote=True)}" readonly>'
                 if username == ADMIN_USERNAME else
                 f'<input name="cargo" maxlength="100" value="{attr("cargo")}" required>')
    operator_fields = f"""
<label>Nombre del operador<input name="operador" maxlength="120" value="{attr('operador')}" required></label>
<label>Cédula<input name="identificacion" maxlength="40" value="{attr('identificacion')}" required></label>
<label>Cargo>{job_field}</label>
"""
    guidance = ("Marca Sí si está conforme y No si hay una novedad. Usa No aplica si el punto no corresponde "
                "al equipo y explica el motivo. Si el componente existe y no pudiste revisarlo, marca Sin verificar. "
                "Un punto obligatorio marcado No aplica deja la inspección incompleta.")
    records = []
    for identifier, when, reviewer, answers, notes, severity, action, closer, closed_at, operator, document, job, signed_at, raw_data in history:
        label = INSPECTION_STATES[severity][0]
        points = "".join(
            f'<li>{escape(text)} — {CHECK_STATES[state]}'
            f'{": " + escape(observation) if observation else ""}</li>'
            for text, state, observation in check_answers(answers)
        )
        operator_details = " · ".join(escape(value) for value in (operator, document, job) if value)
        closure = (
            f'<p class="notes">Cierre por {escape(closer)} · {escape(closed_at)}<br>{escape(action)}</p>'
            if closed_at else ""
        )
        signature = (
            f'Firma confirmada por {escape(reviewer)} · {escape(signed_at)}'
            if signed_at else 'Sin firma registrada.'
        )
        data = json.loads(raw_data or "{}")
        controls = escape(data.get("revision",""))
        if username == ADMIN_USERNAME:
            common = f'''{token_input}<input type="hidden" name="registro" value="{identifier}">
            <input type="hidden" name="version" value="{data.get("revision_id","original")}">
            <label>Motivo<input name="motivo" maxlength="300" required></label>
            <label>Contraseña del administrador<input type="password" name="firma" required autocomplete="current-password"></label>'''
            controls += f'''<p><a href="/equipos/{key}?editar={identifier}#corregir">Editar</a></p>
            <details><summary>Eliminar</summary><form method="post" action="/equipos/{key}/eliminar" onsubmit="return confirm('¿Estás seguro de eliminar este archivo?')">{common}<button>Eliminar registro</button></form></details>'''
            if editing == str(identifier):
                original = items if raw_data and not data.get("legacy") else LEGACY_EQUIPMENT[key][1]
                previous = {f"{field}{i}":[val] for i,(_,st,obs) in enumerate(check_answers(answers)) for field,val in (("item",st if st!="critical" else "issue"),("obs",obs))}
                controls += f'''<section id="corregir"><h3>Corregir inspección de {escape(when)}</h3>
                <p>El original firmado queda en auditoría. La corrección se atribuye al administrador.</p>
                <form class="check-form" method="post" action="/equipos/{key}/editar">{equipment_checklist_table(original,previous)}
                <label>Novedades<textarea name="novedades" maxlength="2000">{escape(notes)}</textarea></label>{common}<button>Guardar corrección</button></form></section>'''
        records.append(f'<details {"open" if editing==str(identifier) else ""}><summary>{escape(hand_label(raw_data))+" · " if key in HAND_CATALOG else ""}{escape(when)} · {escape(reviewer)} · {label}</summary>'
                       f'<p>{operator_details}</p><p>{signature}</p><a href="/equipos/{key}/pdf/{identifier}">Descargar PDF</a>'
                       f'<ul>{points}</ul><p class="notes">{escape(notes) or "Sin novedades."}</p>{closure}{controls}</details>' )
    message = f'<p role="status" class="{"error" if error else ""}">{escape(feedback)}</p>' if feedback else ""
    recovery = f"""
<div id="firma-aviso" role="alert" hidden><p></p>
<a href="/ingresar" target="_blank" rel="noopener">Abrir el ingreso en otra pestaña</a></div>
<script>
(() => {{
 const form=document.querySelector('#equipment-inspection');
 for(const row of document.querySelectorAll('.inspection-table tr')){{ 
  const note=row.querySelector('textarea');
  if(!note) continue;
  const update=()=>{{
   const state=row.querySelector('input:checked')?.value;
   note.required=state==='na'||state==='issue';
   note.placeholder=state==='na'?'Explica por qué no aplica':state==='issue'?'Describe el hallazgo':'Observaciones';
   note.setCustomValidity(note.required&&!note.value.trim()?note.placeholder:'');
  }};
  row.addEventListener('input',update);
  update();
 }}
 const box=document.querySelector('#firma-aviso');
 form.before(box);
 let busy=false;
 form.addEventListener('submit',async e=>{{
  e.preventDefault();
  if(busy)return;
  busy=true;
  const button=form.querySelector('button[type=submit]');
  button.disabled=true;
  box.hidden=true;
  try{{
   const res=await fetch('/sesion-activa',{{cache:'no-store'}});
   if(!res.ok || res.redirected)throw Error('Sesión vencida. Ingresa de nuevo en otra pestaña y regresa aquí para firmar.');
   const data=await res.json();
   if(data.usuario!==form.dataset.cuenta || (data.usuario!=='admin' && data.equipo!=='{key}'))
    throw Error('Cambió la cuenta o el equipo asignado. Verifica el acceso antes de firmar.');
   if(form.elements.sesion.value!==data.sesion){{
    form.elements.sesion.value=data.sesion;
    throw Error('Sesión renovada. Escribe nuevamente la contraseña para confirmar la firma.');
   }}
   HTMLFormElement.prototype.submit.call(form);
  }}catch(err){{
   busy=false;
   button.disabled=false;
   form.elements.firma.value='';
   box.hidden=false;
   box.querySelector('p').textContent='No se guardó la inspección. '+err.message;
   box.scrollIntoView({{block:'center'}});
  }}
 }});
}})();
</script>"""
    return f"""
<a class="back" href="{'/herramientas' if key in HAND_CATALOG else '/equipos'}">Volver a {'Herramientas' if key in HAND_CATALOG else 'Equipos'}</a>
{message}{''.join(alerts)}
<section class="module equipment-checklist">
{f'<div style="text-align:right;color:#984000"><small>CONTROL DE CALIDAD</small><br><strong>{inspection_code(key)}</strong></div>' if inspection_code(key) else ''}
<div class="checklist-brand">
<h2>{INSPECTION_TITLE} · {escape(name)}</h2>
{loconstruimos_logo("checklist-logo")}
</div>
{instructions}<p>{guidance} Registra solo las verificaciones autorizadas para el operador.</p>
<form id="equipment-inspection" data-cuenta="{escape(username or '',quote=True)}" class="check-form" method="post" action="/equipos/{key}/inspecciones">
{token_input}
<input type="hidden" name="solicitud" value="{attr('solicitud',token_urlsafe(18))}">
<div class="sample-form inspection-meta">
<label>Equipo<input value="{escape(name, quote=True)}" readonly></label>
<div>Hora de Colombia · <strong id="clock">{now}</strong><br>Al firmar se registra la hora del servidor. Solo el administrador puede corregir o eliminar el registro.</div>
<script>(()=>{{const start=performance.now(),base=Date.parse("{now.replace(' ','T')}-05:00");setInterval(()=>document.getElementById('clock').textContent=new Date(base+performance.now()-start).toLocaleString('es-CO',{{timeZone:'America/Bogota'}}),1000)}})()</script>
<label>Proyecto / obra<input readonly value="{WORK_SITE}"></label>{extras}</div>
{grouped_checklist}
<label>Novedades<textarea name="novedades" maxlength="2000" rows="3" placeholder="Agrega novedades generales del turno.">{attr("novedades")}</textarea></label>
<fieldset class="check-point signature-block">
<legend>Datos de quien diligencia</legend>{declaration}
<label>Firma con contraseña
<input name="firma" type="password" autocomplete="current-password" maxlength="128" required></label>
{operator_fields}
</fieldset>
<div><button type="submit">Firmar y guardar inspección</button></div>
</form>{recovery}</section>
<section class="module"{" hidden" if not username else ""}><h2>Historial de inspecciones</h2>
<form class="report-actions" method="get" action="/equipos/{key}">
<label>Filtrar por fecha <input type="date" name="dia" value="{escape(day, quote=True)}"></label>
<button type="submit">Filtrar</button><a href="/equipos/{key}">Ver todos</a></form>
{''.join(records) or '<p>Aún no hay inspecciones registradas.</p>'}</section>
"""


WORK_DB = DATA_DIR / "obra.sqlite3"
WORK_ITEMS = {
    "Preliminares": "Estudios de suelos|Levantamiento topográfico|Localización y replanteo|Cerramiento|Campamento|Instalaciones provisionales|Demolición|Descapote|Limpieza del terreno",
    "Movimiento de tierras": "Excavación manual|Excavación mecánica|Entibado|Retiro de sobrantes|Relleno compactado|Nivelación|Mejoramiento de suelo|Drenaje provisional",
    "Cimentación": "Pilotes|Micropilotes|Caissons|Solado|Zapatas|Dados|Pedestales|Vigas de cimentación|Losa de cimentación|Muros de contención|Filtros y drenajes",
    "Estructura": "Acero de refuerzo|Formaleta|Columnas|Pantallas|Vigas|Placas de entrepiso|Escaleras|Rampas|Losas de cubierta|Estructura metálica|Desencofrado|Apuntalamiento",
    "Concreto": "Producción en planta|Transporte interno|Bombeo|Fundida|Vibrado|Afinado|Curado|Juntas de construcción|Control de calidad",
    "Mampostería": "Muros en bloque|Muros en ladrillo|Divisiones livianas|Dinteles|Cintas de amarre|Pañete|Regatas y resanes",
    "Instalaciones": "Red hidráulica|Red sanitaria|Red pluvial|Red de gas|Red contra incendios|Canalizaciones eléctricas|Cableado|Tableros eléctricos|Puesta a tierra|Iluminación|Voz y datos|Ventilación|Ascensores|Aparatos sanitarios|Pruebas de redes",
    "Cubiertas y fachadas": "Impermeabilización|Tejas|Canales y bajantes|Fachada|Ventanería|Vidrios|Sellos y juntas",
    "Acabados": "Alistado de pisos|Pisos|Enchapes|Estuco|Pintura|Cielo raso|Guardaescobas|Carpintería de madera|Carpintería metálica|Puertas|Barandas|Muebles de cocina|Mesones|Grifería",
    "Urbanismo": "Subbase granular|Base granular|Pavimentos|Andenes|Sardineles|Adoquines|Parqueaderos|Paisajismo|Alumbrado exterior|Señalización|Redes exteriores|Zonas comunes",
    "Entrega": "Pruebas de funcionamiento|Aseo final|Corrección de pendientes|Planos récord|Entrega de zonas comunes|Entrega de viviendas|Liquidación de obra"
}
WORK_CATEGORIES = (*WORK_ITEMS, "Otros")
WORK_UNITS = ("%","m³", "m²", "m", "kg", "t", "und", "jornada", "hora", "global", "Otra")
WORK_EVENTS = ("Avance", "Retraso", "Incidencia técnica", "Suministro", "Equipo", "Calidad", "Seguridad", "Otro")
WORK_CONCEPTS = {
    "programa": ("Contrastar avance y programación", "Se recomienda contrastar las cantidades ejecutadas con el cronograma vigente por frente y actividad."),
    "restricciones": ("Revisar restricciones del siguiente corte", "Se propone verificar las restricciones de personal, equipos y suministro antes de programar el siguiente corte."),
    "calidad": ("Revisar hallazgos y registros de calidad", "Se recomienda cerrar las novedades de calidad con sus registros y evidencia de seguimiento."),
    "equipos": ("Revisar disponibilidad de equipos", "Se propone verificar la disponibilidad de los equipos y el cierre de las alertas aplicables."),
    "cantidades": ("Conciliar cantidades con el responsable", "Se recomienda conciliar las cantidades del corte con el responsable de la actividad antes de su validación."),
}


FINISH_PATH = "/obra/acabados"
FINISH_ITEMS = {
    "Pintura y estuco": "Uniformidad de color, cubrimiento y terminación de filos",
    "Pisos y enchapes": "Alineación, juntas, piezas y remates",
    "Puertas y carpintería": "Ajuste, apertura, herrajes y acabado",
    "Ventanas y vidrios": "Sellos, rayaduras, cierre y deslizamiento",
    "Cielo raso": "Encuentros, juntas y continuidad superficial",
    "Aparatos sanitarios": "Fijación, funcionamiento y fugas visibles",
    "Grifería y redes": "Accionamiento, drenaje y sellado",
    "Electricidad": "Apariencia, fijación y alineación de placas",
    "Muebles y mesones": "Nivelación, cantos, sellos y apertura",
    "Fachada": "Revestimiento, juntas y remates",
    "Otros": "Especificar la revisión en las observaciones",
}
FINISH_FLOW = {"Pendiente": ("Por verificar",), "Por verificar": ("Cerrado", "Pendiente")}
FINISH_RESULTS = ("Conforme","Pendiente")


def finish_save(form, user):
    def field(key, limit=80, required=True):
        return work_field(form,key,limit,required)
    result = field("resultado")
    note = field("observacion",600,False)
    photo = checked_photo(field("foto",500000,False))
    key = field("registro",12,False)
    now = local_timestamp()
    with connect(WORK_DB) as db:
        db.execute("BEGIN IMMEDIATE")
        if key:
            row = db.execute("SELECT state,version FROM finishes WHERE id=?", (key,)).fetchone()
            if not row or result not in FINISH_FLOW.get(row[0],()) or str(row[1]) != field("version"):
                raise ValueError("La revisión cambió. Consulta el historial actualizado.")
            if not note:
                raise ValueError("Describe la intervención o la verificación.")
            db.execute("UPDATE finishes SET state=?, version=version+1 WHERE id=?", (result,key))
        else:
            item = field("acabado")
            if item not in FINISH_ITEMS or result not in FINISH_RESULTS:
                raise ValueError("Selecciona el acabado y el resultado.")
            due = ""
            if result == "Pendiente":
                due = work_date(form,"plazo")
                if due < now[:10] or not note:
                    raise ValueError("Describe el hallazgo y selecciona una fecha desde hoy.")
            key = db.execute("""INSERT INTO finishes
                (zone,unit,room,item,owner,due,state) VALUES(?,?,?,?,?,?,?)""",
                (field("torre"),field("unidad"),field("ambiente"),item,field("responsable"),due,result)).lastrowid
        db.execute("INSERT INTO finish_log(record,stamp,author,result,note,photo) VALUES(?,?,?,?,?,?)",
                   (key,now,user,result,note,photo))
    return int(key)


def finish_page(token,query,error=""):
    today = concrete_today()
    with connect(WORK_DB) as db:
        db.row_factory = Row
        rows = db.execute("SELECT * FROM finishes ORDER BY id DESC").fetchall()
        owners = {r[0] for r in db.execute("SELECT DISTINCT responsible FROM activities")}
        owners.update(r["owner"] for r in rows)
        key = query.get("id",[""])[0]
        events = db.execute("SELECT * FROM finish_log WHERE record=? ORDER BY id",(key,)).fetchall() if key else []
    def options(values):
        return "".join(f'<option>{escape(v)}</option>' for v in values)
    def late(r):
        return r["state"] in FINISH_FLOW and r["due"] < today
    def label(r):
        return " · ".join(escape(r[k]) for k in ("zone","unit","room"))
    counts = [sum(r["state"]==s for r in rows) for s in FINISH_FLOW]
    common = f"""<input type="hidden" name="sesion" value="{escape(token)}">"""
    evidence = """<label class="wide">Observaciones<textarea maxlength="600" name="observacion"></textarea></label>
    <label class="wide">Evidencia · tomar o elegir foto<input type="file" accept="image/*" id="archivo">
    <input type="hidden" name="foto"><img hidden alt="Vista previa" id="previa"></label>"""
    output = f"""<div id="acabados"><a class="back" href="/obra">← Actividades de Obra</a>
    <section class="module"><strong>{WORK_SITE}</strong>
    <h2>Inspección de acabados</h2><p role="alert" style="color:#ae2600">{escape(error)}</p>
    <div class="fa-count"><span><b>{len(rows)}</b> Revisiones</span><span><b>{counts[0]}</b> Pendientes</span>
    <span><b>{counts[1]}</b> Por verificar</span><span style="color:#a32600"><b>{sum(map(late,rows))}</b> Vencidas</span></div>
    <p class="fa-actions"><a class="back" href="{FINISH_PATH}">Todas las inspecciones</a>
    <a class="back" href="{FINISH_PATH}?nueva=1">＋ Nueva inspección</a>
    <button type="button" onclick="print()">Imprimir / Guardar PDF</button></p></section>"""
    if key:
        r = next((x for x in rows if str(x["id"])==key),None)
        if not r:
            return output+"<p>Inspección no encontrada.</p></div>"
        output += f"""<section class="module"><h2>#{key} · {r['item']}</h2>
        <strong>{label(r)}</strong><p>{FINISH_ITEMS[r['item']]}</p>
        <p>Responsable · {escape(r['owner'])} · {r['state']} {r['due']} {' · Vencida' if late(r) else ''}</p>"""
        for e in events:
            img = f'<a href="{escape(e["photo"])}" download="acabado-{key}-{e["id"]}.jpg"><img src="{escape(e["photo"])}" alt="Evidencia"></a>' if e["photo"] else ""
            output += f"""<article><b>{e['result']}</b> · {e['stamp']} · {escape(e['author'])}
            <p>{escape(e['note'])}</p>{img}</article>"""
        if r["state"] in FINISH_FLOW:
            output += f"""<form class="sample-form" method="post" action="{FINISH_PATH}">{common}
            <input type="hidden" name="registro" value="{key}"><input type="hidden" name="version" value="{r['version']}">
            <label>Resultado de seguimiento<select required name="resultado"><option value="">Seleccionar</option>
            {options(FINISH_FLOW[r['state']])}</select></label>{evidence}
            <button>Guardar seguimiento</button></form>"""
        output += "</section>"
    elif query.get("nueva"):
        output += f"""<section class="module"><h2>Nueva inspección</h2>
        <form action="{FINISH_PATH}" method="post" class="sample-form">{common}
        <label>Torre o bloque<input required name="torre" maxlength="80" placeholder="Torre 1"></label>
        <label>Apartamento o zona común<input required name="unidad" maxlength="80" placeholder="402"></label>
        <label>Ambiente<input required name="ambiente" list="espacios" maxlength="80"><datalist id="espacios">
        {options(['Sala','Comedor','Alcoba principal','Alcoba auxiliar','Cocina','Baño','Balcón','Zona de ropas','Circulación','Escaleras','Parqueadero'])}</datalist></label>
        <label>Responsable o contratista<input required name="responsable" list="personas" maxlength="80">
        <datalist id="personas">{options(sorted(owners))}</datalist></label>
        <label>Acabado<select required name="acabado"><option value="">Seleccionar</option>
        {''.join(f'<option data-guide="{v}">{k}</option>' for k,v in FINISH_ITEMS.items())}</select><small id="guia"></small></label>
        <label>Resultado<select required name="resultado"><option value="">Seleccionar</option>{options(FINISH_RESULTS)}</select></label>
        <label id="compromiso">Fecha de corrección<input type="date" min="{today}" name="plazo"></label>
        {evidence}<button>Guardar inspección</button></form></section>"""
    else:
        output += f"""<section class="module"><h2>Historial por ubicación</h2>
        <div class="sample-form"><label>Buscar<input id="buscar" placeholder="Torre, unidad, acabado o responsable"></label>
        <label>Estado<select id="estado"><option value="">Todos</option>{options(['Pendiente','Por verificar','Conforme','Cerrado','Vencida'])}</select></label></div>
        <p id="sin">Sin coincidencias. Prueba otro filtro o registra una inspección.</p>"""
        for r in rows:
            output += f"""<article data-state="{r['state']}" data-late="{int(late(r))}">
            <strong>#{r['id']} · {label(r)}</strong><p>{r['item']} · {escape(r['owner'])}</p>
            <b>{r['state']}</b> {r['due']} {'<mark>Vencida</mark>' if late(r) else ''}
            <a class="back" href="{FINISH_PATH}?id={r['id']}">Ver seguimiento →</a></article>"""
        output += "</section>"
    return output + FINISH_UI


FINISH_UI = """
<style>
#acabados{display:grid;gap:16px;overflow-wrap:anywhere}
#acabados img{max-width:100%;max-height:360px;border-radius:12px}
#acabados article{border-top:1px solid #ffd4aa;padding:18px 0;break-inside:avoid}
#acabados article b{color:#a63e00}#acabados article a{display:block;width:fit-content;margin-top:10px}
.fa-count{display:grid;grid-template-columns:repeat(auto-fit,minmax(125px,1fr));gap:8px}
.fa-count span{background:#fff4e6;border-radius:14px;padding:12px}
.fa-count b{display:block;font-size:1.8rem}.fa-actions{display:flex;gap:10px;flex-wrap:wrap;align-items:center}
@media print{header,nav,.account,#acabados .back,.fa-actions,#acabados .sample-form{display:none!important}#acabados{display:block}}
</style></div>
<script>
(()=>{
 const root=document.querySelector('#acabados'), form=root.querySelector('form');
 if(!form){
  const filter=()=>{
   let n=0;
   for(const a of root.querySelectorAll('article[data-state]')){
    a.hidden=!a.textContent.toLowerCase().includes(buscar.value.trim().toLowerCase()) ||
     !!(estado.value && estado.value!==a.dataset.state && !(estado.value==='Vencida' && a.dataset.late==='1'));
    if(!a.hidden)n++;
   }
   sin.hidden=n>0;
  };
  const buscar=root.querySelector('#buscar'),estado=root.querySelector('#estado'),sin=root.querySelector('#sin');
  if(buscar){buscar.oninput=estado.onchange=filter;filter()}
  return;
 }
 const f=form.elements, file=root.querySelector('#archivo'), preview=root.querySelector('#previa');
 function sync(){
  if(f.acabado)root.querySelector('#guia').textContent=f.acabado.selectedOptions[0].dataset.guide||'';
  f.observacion.required=!!f.registro || f.resultado.value==='Pendiente';
  if(f.plazo){
   f.plazo.required=f.resultado.value==='Pendiente';
   f.plazo.parentNode.style.display=f.plazo.required?'':'none';
   f.plazo.disabled=!f.plazo.required;
  }
 }
 form.onchange=sync;sync();
 file.onchange=async()=>{
  f.foto.value='';preview.hidden=true;file.setCustomValidity('');
  const chosen=file.files[0];if(!chosen)return;
  file.setCustomValidity('Procesando foto…');
  try{
   const img=await createImageBitmap(chosen);
   if(file.files[0]!==chosen){img.close();return}
   const canvas=document.createElement('canvas'),s=Math.min(1,1280/Math.max(img.width,img.height));
   canvas.width=Math.max(1,Math.round(img.width*s));canvas.height=Math.max(1,Math.round(img.height*s));
   canvas.getContext('2d').drawImage(img,0,0,canvas.width,canvas.height);img.close();
   let data;
   for(const q of [.82,.68,.52,.36,.22]){
    data=canvas.toDataURL('image/jpeg',q);if(data.length<=320000)break;
   }
   if(data.length>500000||!data.startsWith('data:image/jpeg;base64,'))throw Error();
   preview.src=f.foto.value=data;preview.hidden=false;file.setCustomValidity('');
  }catch(e){file.setCustomValidity('Elige otra imagen en JPG o PNG.');file.reportValidity()}
 };
 form.onsubmit=()=>{form.querySelector('button').disabled=true};
})();
</script>"""


def init_work():
    with connect(WORK_DB) as db:
        db.executescript("""
            CREATE TABLE IF NOT EXISTS finishes (
                id INTEGER PRIMARY KEY, zone TEXT, unit TEXT, room TEXT, item TEXT, owner TEXT,
                due TEXT, state TEXT, version INTEGER NOT NULL DEFAULT 1);
            CREATE TABLE IF NOT EXISTS finish_log (
                id INTEGER PRIMARY KEY, record INTEGER REFERENCES finishes(id),
                stamp TEXT, author TEXT, result TEXT, note TEXT, photo TEXT);
            CREATE INDEX IF NOT EXISTS finish_records ON finish_log(record);
            CREATE TABLE IF NOT EXISTS activities (
                id INTEGER PRIMARY KEY, name TEXT NOT NULL, category TEXT NOT NULL,
                area TEXT NOT NULL, responsible TEXT NOT NULL, unit TEXT NOT NULL,
                plan_quantity TEXT NOT NULL, plan_start TEXT NOT NULL, plan_end TEXT NOT NULL,
                notes TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS work_cuts (
                id INTEGER PRIMARY KEY, activity_id INTEGER NOT NULL REFERENCES activities(id),
                cut_day TEXT NOT NULL, quantity TEXT NOT NULL, notes TEXT NOT NULL,
                request_id TEXT NOT NULL UNIQUE
            );
            CREATE INDEX IF NOT EXISTS work_cuts_activity ON work_cuts(activity_id, cut_day);
            CREATE TABLE IF NOT EXISTS work_events (
                id INTEGER PRIMARY KEY, event_day TEXT NOT NULL,
                activity_id INTEGER REFERENCES activities(id), category TEXT NOT NULL,
                notes TEXT NOT NULL, request_id TEXT NOT NULL UNIQUE
            );
        """)
        if "registered" not in {x[1] for x in db.execute("PRAGMA table_info(activities)")}:
            db.execute("ALTER TABLE activities ADD COLUMN registered TEXT NOT NULL DEFAULT ''")


def work_number(value):
    label = format(value, "f")
    return label.rstrip("0").rstrip(".") if "." in label else label


def work_field(form, key, limit, required=True):
    value = form.get(key, [""])[0].strip()
    if len(value) > limit or (required and not value):
        raise ValueError("Completa o corrige el campo " + key.replace("_", " ") + ".")
    return value


def work_date(form, key):
    value = work_field(form, key, 10)
    if not valid_fundida_day(value):
        raise ValueError("Selecciona una fecha válida.")
    return value


def work_quantity(form, key):
    value = work_field(form, key, 18).replace(",", ".")
    if not fullmatch(r"[0-9]{1,12}(?:[.][0-9]{1,4})?", value) or Decimal(value) <= 0:
        raise ValueError("Registra una cantidad positiva, con hasta cuatro decimales.")
    return work_number(Decimal(value))


def save_work(form, action):
    with connect(WORK_DB) as db:
        db.execute("PRAGMA foreign_keys=ON")
        if action == "actividad":
            start, end = work_date(form, "inicio"), work_date(form, "fin")
            if end < start:
                raise ValueError("La fecha de fin debe ser igual o posterior a la de inicio.")
            registered = work_date(form, "registro")
            if work_field(form,"duracion",7) != str(work_days(start,end)):
                raise ValueError("Revisa la duración. Se cuentan los días calendario de inicio y fin.")
            category = work_field(form, "capitulo", 40)
            unit = work_field(form, "unidad", 12)
            if category not in WORK_CATEGORIES or unit not in WORK_UNITS:
                raise ValueError("Selecciona un capítulo y una unidad de la lista.")
            if unit == "Otra":
                unit = work_field(form, "otra_unidad", 24)
            values = (work_field(form, "actividad", 140), category, work_field(form, "frente", 100, False),
                      work_field(form, "responsable", 100), unit,
                      work_quantity(form, "cantidad_programada"), start, end,
                      work_field(form, "observaciones", 1500, False), registered)
            identifier = work_field(form, "id", 18, False)
            if identifier:
                if not fullmatch(r"[0-9]{1,18}", identifier):
                    raise ValueError("Actividad inválida.")
                db.execute("BEGIN IMMEDIATE")
                existing = db.execute("SELECT unit FROM activities WHERE id=?", (int(identifier),)).fetchone()
                if not existing:
                    raise ValueError("La actividad no existe.")
                if existing[0] != unit and db.execute("SELECT 1 FROM work_cuts WHERE activity_id=?", (int(identifier),)).fetchone():
                    raise ValueError("La unidad de una actividad con cortes registrados no puede cambiarse.")
                db.execute("""UPDATE activities SET name=?, category=?, area=?, responsible=?, unit=?,
                              plan_quantity=?, plan_start=?, plan_end=?, notes=?, registered=? WHERE id=?""", (*values, int(identifier)))
            else:
                db.execute("""INSERT INTO activities(name,category,area,responsible,unit,plan_quantity,plan_start,plan_end,notes,registered)
                              VALUES(?,?,?,?,?,?,?,?,?,?)""", values)
            return
        day = work_date(form, "fecha")
        request_id = work_field(form, "solicitud", 48)
        if not fullmatch(r"[A-Za-z0-9_-]{20,48}", request_id):
            raise ValueError("Actualiza el formulario antes de guardar.")
        activity = work_field(form, "actividad_id", 18, action == "corte")
        if activity and (not fullmatch(r"[0-9]{1,18}", activity) or not db.execute("SELECT 1 FROM activities WHERE id=?", (int(activity),)).fetchone()):
            raise ValueError("Selecciona una actividad válida.")
        activity_id = int(activity) if activity else None
        if action == "corte":
            if day > concrete_today():
                raise ValueError("Un corte ejecutado no puede tener fecha futura.")
            quantity = work_quantity(form, "cantidad_ejecutada")
            notes = work_field(form, "observaciones", 1500, False)
            db.execute("""INSERT INTO work_cuts(activity_id,cut_day,quantity,notes,request_id)
                          VALUES(?,?,?,?,?) ON CONFLICT(request_id) DO NOTHING""",
                       (activity_id, day, quantity, notes, request_id))
        else:
            category = work_field(form, "tipo_novedad", 40)
            if category not in WORK_EVENTS:
                raise ValueError("Selecciona un tipo de novedad de la lista.")
            notes = work_field(form, "detalle", 2000)
            db.execute("""INSERT INTO work_events(event_day,activity_id,category,notes,request_id)
                          VALUES(?,?,?,?,?) ON CONFLICT(request_id) DO NOTHING""",
                       (day, activity_id, category, notes, request_id))


def work_data():
    with connect(WORK_DB) as db:
        db.row_factory = Row
        db.execute("BEGIN")
        return (
            db.execute("SELECT * FROM activities ORDER BY plan_start, id").fetchall(),
            db.execute("SELECT * FROM work_cuts ORDER BY cut_day,id").fetchall(),
            db.execute("SELECT * FROM work_events ORDER BY event_day,id").fetchall(),
        )


def work_days(start, end):
    return (date.fromisoformat(end)-date.fromisoformat(start)).days + 1


def expected_progress(a, day):
    duration = work_days(a["plan_start"], a["plan_end"])
    elapsed = max(0, min(duration, work_days(a["plan_start"], day)))
    return Decimal(elapsed) / duration * 100


def work_progress(activity, cuts, day):
    total = sum((Decimal(cut["quantity"]) for cut in cuts if cut["cut_day"] <= day), Decimal(0))
    plan = Decimal(activity["plan_quantity"])
    progress = total / plan * 100
    if total >= plan:
        state = "Meta alcanzada" if total == plan else "Por encima de la meta"
    elif day > activity["plan_end"]:
        state = "Fuera de plazo"
    elif progress < expected_progress(activity, day):
        state = "Avance rezagado"
    elif total:
        state = "En ejecución"
    elif day >= activity["plan_start"]:
        state = "Sin ejecución registrada"
    else:
        state = "Programada"
    return total, progress, state


def work_gantt(activities, cuts_by_activity, current):
    if not activities:
        return "<p>Registra una actividad para ver el cronograma.</p>"
    dates = [day for a in activities for day in (a["plan_start"], a["plan_end"])]
    dates += [cut["cut_day"] for cuts in cuts_by_activity.values() for cut in cuts]
    first, last = map(date.fromisoformat, (min(dates), max(dates)))
    span = (last - first).days + 1
    def track(start, end, cls, caption):
        offset = (date.fromisoformat(start) - first).days / span * 100
        width = ((date.fromisoformat(end) - date.fromisoformat(start)).days + 1) / span * 100
        return f'<span class="gantt-bar {cls}" style="left:{offset:.5f}%;width:{width:.5f}%" title="{escape(caption, quote=True)}"></span>'
    ticks = sorted({round((span - 1) * i / 4) for i in range(5)})
    labels = "".join(
        f'<span style="left:{offset/max(span-1,1)*100:.5f}%">{(first+timedelta(days=offset)):%d/%m/%y}</span>'
        for offset in ticks
    )
    rows = []
    for activity in activities:
        cuts = cuts_by_activity.get(activity["id"], [])
        total, percent, _ = work_progress(activity, cuts, current)
        planned = track(activity["plan_start"], activity["plan_end"], "planned",
                        f'Programación: {activity["plan_start"]} a {activity["plan_end"]}')
        actual = ""
        if cuts:
            actual = track(cuts[0]["cut_day"], cuts[-1]["cut_day"], "actual",
                           f'Ejecución registrada: {cuts[0]["cut_day"]} a {cuts[-1]["cut_day"]}')
        rows.append(f'<div class="gantt-row"><div><b>{escape(activity["name"])}</b>'
                    f'<small>{escape(activity["plan_start"])} a {escape(activity["plan_end"])} · {percent:.1f}% ejecutado</small></div>'
                    f'<div class="gantt-track">{planned}{actual}</div></div>')
    return f'<div class="work-gantt-wrap"><div class="work-gantt"><div class="gantt-row"><b>Actividad</b><div class="gantt-axis">{labels}</div></div>{"".join(rows)}</div></div>'


def work_dashboard(token, start, end, saved="", error="", editing=None, values=None, report_choices=(), report_note=""):
    activities, cuts, events = work_data()
    values = values or {}
    current = concrete_today()
    csrf = f'<input type="hidden" name="sesion" value="{escape(token, quote=True)}">'
    def field(key, default=""):
        return escape(values.get(key, [default])[0], quote=True)
    activity = next((a for a in activities if a["id"] == editing), None)
    if activity and not values:
        stored_unit = activity["unit"]
        values = {k: [str(v)] for k, v in {
            "actividad":activity["name"], "capitulo":activity["category"], "frente":activity["area"],
            "responsable":activity["responsible"], "unidad":stored_unit if stored_unit in WORK_UNITS else "Otra",
            "otra_unidad":"" if stored_unit in WORK_UNITS else stored_unit, "id":activity["id"],
            "cantidad_programada":activity["plan_quantity"], "inicio":activity["plan_start"],
            "registro":activity["registered"] or current, "duracion":work_days(activity["plan_start"],activity["plan_end"]), "fin":activity["plan_end"], "observaciones":activity["notes"],
        }.items()}
    cuts_by = {}
    for cut in cuts:
        cuts_by.setdefault(cut["activity_id"], []).append(cut)
    controls = [(str(a["id"]), f'{a["name"]} · {a["unit"]}') for a in activities]
    alerts = []
    catalog = "".join(f'<option value="{item}" data-chapter="{chapter}">{chapter}</option>' for chapter,items in WORK_ITEMS.items() for item in items.split("|"))
    per_activity = []
    for a in activities:
        group = cuts_by.get(a["id"], [])
        through_end = [cut for cut in group if cut["cut_day"] <= end]
        total, percent, state = work_progress(a, through_end, end)
        period = sum((Decimal(cut["quantity"]) for cut in through_end if cut["cut_day"] >= start), Decimal(0))
        a_id = a["id"]
        _, actual, status = work_progress(a,group,current)
        target = expected_progress(a,current)
        if status in ("Fuera de plazo","Avance rezagado"):
            overdue = work_days(a["plan_end"],current)-1
            color = "#ac2617" if overdue>0 else "#914300"
            title = f"Vencida hace {overdue} día(s)" if overdue>0 else status
            alerts.append(f'<li style="border-left:4px solid {color};padding:10px;margin:8px 0;background:#fff5eb"><strong style="color:{color}">{title} · {escape(a["name"])}</strong> · {escape(a["area"])}<br>{escape(a["responsible"] or "Sin encargado")} · Fin {a["plan_end"]}<br>Real {actual:.1f}% / previsto {target:.1f}% · Brecha {target-actual:.1f} puntos</li>')
        per_activity.append(
            f'<tr><th scope="row">{escape(a["name"])}<br><small>{escape(a["category"])} · {escape(a["area"])}</small></th><td>{escape(a["responsible"] or "—")}<br>Registro {a["registered"] or "—"}</td>'
            f'<td>{a["plan_start"]} a {a["plan_end"]}<br>{work_days(a["plan_start"],a["plan_end"])} días</td>'
            f'<td>{escape(a["plan_quantity"])} {escape(a["unit"])}</td><td>{work_number(period)}</td>'
            f'<td>{work_number(total)}</td><td><progress max="100" value="{min(percent,100):.3f}" style="accent-color:#ea7100;width:100px"></progress><br>{percent:.1f}% / {expected_progress(a,end):.1f}%</td><td>{escape(state)}</td>'
            f'<td><a href="/obra?editar={a_id}#actividad-form">Editar</a></td></tr>'
        )
    names = {a["id"]: a["name"] for a in activities}
    units = {a["id"]: a["unit"] for a in activities}
    messages = (
        f'<p role="alert" class="error">{escape(error)}</p>' if error else
        '<p role="status">Registro guardado.</p>' if saved else ""
    )
    cut_list = "".join(
        f'<li><b>{escape(c["cut_day"])} · {escape(names[c["activity_id"]])}</b> · {escape(c["quantity"])} {escape(units[c["activity_id"]])}'
        f'{(" · " + escape(c["notes"])) if c["notes"] else ""}</li>'
        for c in cuts if start <= c["cut_day"] <= end
    ) or "<li>Sin cortes en este periodo.</li>"
    event_list = "".join(
        f'<li><b>{escape(n["event_day"])} · {escape(n["category"])}</b> · '
        f'{escape(names.get(n["activity_id"], "General"))} · {escape(n["notes"])}</li>'
        for n in events if start <= n["event_day"] <= end
    ) or "<li>Sin novedades de Obra en este periodo.</li>"
    concept_options = "".join(
        f'<label class="work-check"><input name="conceptos" type="checkbox" value="{code}"{" checked" if code in report_choices else ""}> {label}</label>'
        for code, (label, _) in WORK_CONCEPTS.items()
    )
    return f"""
{messages}
<a class="card" href="/obra/acabados" style="min-height:auto;background:linear-gradient(110deg,#fff2dd,white);gap:8px">
<strong style="font-size:1.35rem;color:#9f4000">▦　Inspección de acabados →</strong>
<span>Revisa ambientes, registra hallazgos y verifica las correcciones.</span></a>
<div class="work-shortcuts report-actions">
<a href="#actividad-form">Programar actividad</a><a href="#corte-form">Registrar corte</a>
<a href="#novedad-form">Registrar novedad</a><a href="#informe-obra">Informe ejecutivo</a>
</div>
<section class="module"><h2>{WORK_SITE} · Alertas de obra · {len(alerts)}</h2>
<p>Al {current} · Meta al cierre de cada día, con distribución uniforme en días calendario. El avance real suma los cortes registrados.</p>
<ul style="padding:0;list-style:none">{''.join(alerts) or '<li>Sin atrasos registrados.</li>'}</ul></section>
<section class="module"><h2>Programación y ejecución · Gantt</h2>
<div class="gantt-legend"><span class="planned">Programación</span><span class="actual">Periodo con ejecución registrada</span></div>
{work_gantt(activities, cuts_by, current)}
</section>
<section class="module" id="informe-obra"><h2>Seguimiento e informe ejecutivo</h2>
<form action="/obra" method="get" class="sample-form">
<label>Desde<input name="desde" type="date" value="{start}" required></label>
<label>Hasta<input name="hasta" type="date" value="{end}" required></label>
<fieldset class="wide sample-group"><legend>Constructor de conceptos</legend>
{concept_options}
<label>Concepto adicional (opcional)<textarea name="nota" maxlength="800" rows="2">{escape(report_note)}</textarea></label>
</fieldset>
<div class="wide report-actions"><button type="submit">Consultar periodo</button>
<button type="submit" formaction="/obra/informe/pdf">Descargar informe ejecutivo</button></div>
</form>
<div class="table-wrap"><table><thead><tr><th>Actividad</th><th>Encargado</th><th>Plazo</th><th>Programado</th><th>Cantidad del corte</th><th>Acumulado al cierre</th><th>Real / previsto</th><th>Estado</th><th>Acción</th></tr></thead>
<tbody>{''.join(per_activity) or '<tr><td colspan="9">Sin actividades programadas.</td></tr>'}</tbody></table></div>
<h3>Cortes del periodo</h3><ul class="work-list">{cut_list}</ul>
<h3>Novedades de Obra</h3><ul class="work-list">{event_list}</ul>
</section>
<section class="module" id="actividad-form"><h2>{"Editar actividad" if activity else "Programar actividad"}</h2>
<form action="/obra/actividad" method="post" class="sample-form">{csrf}
<input type="hidden" name="id" value="{field('id')}">
<label>Fecha de registro<input type="date" name="registro" value="{field('registro',current)}" required></label>
<datalist id="catalogo">{catalog}</datalist>
<label>Actividad<input list="catalogo" placeholder="Busca un ítem o escribe otro" name="actividad" maxlength="140" value="{field('actividad')}" required></label>
<label>Capítulo{select_options("capitulo", ((v,v) for v in WORK_CATEGORIES), values.get("capitulo", [""])[0])}</label>
<label>Frente o elemento<input name="frente" maxlength="100" value="{field('frente')}"></label>
<label>Encargado<input required name="responsable" maxlength="100" value="{field('responsable')}"></label>
<label>Unidad{select_options("unidad", ((v,v) for v in WORK_UNITS), values.get("unidad", [""])[0])}</label>
<label>Unidad personalizada (si elegiste Otra)<input name="otra_unidad" maxlength="24" value="{field('otra_unidad')}"></label>
<label>Cantidad programada<input name="cantidad_programada" inputmode="decimal" maxlength="18" value="{field('cantidad_programada')}" required></label>
<label>Duración teórica (días calendario)<input name="duracion" type="number" min="1" max="3652059" value="{field('duracion','1')}" required></label>
<label>Fecha de inicio<input name="inicio" type="date" value="{field('inicio',current)}" required></label>
<label>Fecha de finalización<input name="fin" type="date" value="{field('fin',current)}" required></label>
<script>
(()=>{{
 const f=document.querySelector('#actividad-form form').elements;
 f.actividad.oninput=()=>{{
 const hit=Array.from(document.querySelector('#catalogo').options).find(o=>o.value===f.actividad.value);
 if(hit) f.capitulo.value=hit.dataset.chapter;
 }};
 f.inicio.onchange=f.duracion.oninput=()=>{{
 const t=f.inicio.valueAsNumber+(f.duracion.valueAsNumber-1)*86400000;
 if(Number.isFinite(t)&&t<=253402214400000&&f.duracion.valueAsNumber>=1) f.fin.valueAsNumber=t;
 }};
 f.fin.onchange=()=>{{f.duracion.value=1+(f.fin.valueAsNumber-f.inicio.valueAsNumber)/86400000}};
 f.unidad.onchange=()=>{{if(f.unidad.value==='%')f.cantidad_programada.value=100}};
}})();
</script>
<label class="wide">Observaciones<textarea name="observaciones" maxlength="1500" rows="2">{field('observaciones')}</textarea></label>
<div class="wide"><button type="submit">Guardar actividad</button> {('<a href="/obra#actividad-form">Cancelar edición</a>' if activity else '')}</div>
</form></section>
<section class="module" id="corte-form"><h2>Registrar corte de obra</h2>
<p>Ingresa la cantidad ejecutada en este corte. El aplicativo calcula el acumulado.</p>
<form action="/obra/corte" method="post" class="sample-form">{csrf}
<input type="hidden" name="solicitud" value="{token_urlsafe(20)}">
<label>Actividad{select_options("actividad_id", controls)}</label>
<label>Fecha del corte<input type="date" name="fecha" value="{current}" required></label>
<label>Cantidad ejecutada<input name="cantidad_ejecutada" inputmode="decimal" maxlength="18" required></label>
<label class="wide">Observaciones<textarea name="observaciones" maxlength="1500" rows="2"></textarea></label>
<div class="wide"><button type="submit"{' disabled' if not activities else ''}>Guardar corte</button></div></form>
</section>
<section class="module" id="novedad-form"><h2>Registrar novedad</h2>
<form action="/obra/novedad" method="post" class="sample-form">{csrf}
<input type="hidden" name="solicitud" value="{token_urlsafe(20)}">
<label>Fecha<input type="date" name="fecha" value="{current}" required></label>
<label>Tipo{select_options("tipo_novedad", ((v,v) for v in WORK_EVENTS))}</label>
<label>Actividad (opcional){select_options("actividad_id", controls, blank="Novedad general")}</label>
<label class="wide">Descripción<textarea name="detalle" maxlength="2000" rows="3" required></textarea></label>
<div class="wide"><button type="submit">Guardar novedad</button></div></form>
</section>
"""


def work_executive_report(start, end, concepts, note, issued_by=""):
    activities, cuts, events = work_data()
    names = {a["id"]: a["name"] for a in activities}
    cuts_by = {}
    for cut in cuts:
        if cut["cut_day"] <= end:
            cuts_by.setdefault(cut["activity_id"], []).append(cut)
    period_events = [n for n in events if start <= n["event_day"] <= end]
    period_cuts = [c for c in cuts if start <= c["cut_day"] <= end]
    equipment = []
    if issued_by == ADMIN_USERNAME:

        with connect(EQUIPMENT_DB) as db:
            equipment = db.execute("""
                SELECT id,equipment,reviewed_at,answers,notes,severity,action,closed_at,pre_data FROM inspections
                WHERE substr(reviewed_at,1,10) BETWEEN ? AND ? OR
                    (severity=3 AND substr(reviewed_at,1,10) <= ?
                        AND (closed_at IS NULL OR substr(closed_at,1,10) >= ?))
                ORDER BY reviewed_at,id
            """, (start,end,end,start)).fetchall()
    summary = [
        ("Obra y periodo", "", f"{WORK_SITE} · {start} a {end}, inclusive."),
        ("Registros del periodo", "", f"{len(period_cuts)} cortes, {len(period_events)} novedades de Obra."),
        ("Equipos", "", "Incluye inspecciones del periodo y alertas críticas vigentes o cerradas durante el intervalo."),
        ("Base del avance", "", "El corte suma las cantidades de las fechas seleccionadas. El avance acumulado compara la ejecución hasta la fecha de cierre con la cantidad programada vigente por actividad. La meta diaria se distribuye uniformemente en días calendario."),
    ]
    work_rows = []
    delayed = []
    for a in activities:
        group = cuts_by.get(a["id"], [])
        total, percent, state = work_progress(a, group, end)
        period = sum((Decimal(c["quantity"]) for c in group if c["cut_day"] >= start), Decimal(0))
        if state in ("Fuera de plazo","Avance rezagado"):
            delayed.append(f'{a["name"]} ({state})')
        details = f'{a["category"]} · Registro {a["registered"] or "sin fecha"}. Duración teórica {work_days(a["plan_start"],a["plan_end"])} días calendario. Previsto al cierre {expected_progress(a,end):.1f} %. Programación: {a["plan_start"]} a {a["plan_end"]}.'
        if a["area"]:
            details += f' Frente: {a["area"]}.'
        if a["responsible"]:
            details += f' Responsable: {a["responsible"]}.'
        details += (f' Meta: {a["plan_quantity"]} {a["unit"]}; corte: {work_number(period)} {a["unit"]}; '
                    f'acumulado: {work_number(total)} {a["unit"]}; avance: {percent:.1f} %. Estado: {state}.')
        in_period = [c for c in group if c["cut_day"] >= start]
        if group:
            details += f' Primera y última ejecución registrada al cierre: {group[0]["cut_day"]} a {group[-1]["cut_day"]}.'
        for cut in in_period:
            details += f'\nCorte {cut["cut_day"]}: {cut["quantity"]} {a["unit"]}.'
            if cut["notes"]:
                details += " " + cut["notes"]
        if a["notes"]:
            details += "\nObservación de programación: " + a["notes"]
        work_rows.append((f'Actividad {a["id"]:04d}', "", f'{a["name"]}. {details}'))

    equipment_rows = []
    open_alerts = 0
    for identifier, key, reviewed, answers, notes, severity, action, closed_at, raw_tool in equipment:
        name = EQUIPMENT.get(key, (key,))[0]
        if key in HAND_CATALOG:
            name += " · " + hand_label(raw_tool)
        detail = f"{name}. {INSPECTION_STATES[severity][0]}."
        if severity == 3:
            if closed_at and closed_at[:10] <= end:
                detail += f" Alerta cerrada el {closed_at}."
                if action:
                    detail += f" Intervención: {action}"
            else:
                open_alerts += 1
                detail += " Alerta crítica vigente al cierre del periodo."
        if notes:
            detail += "\nNovedad general: " + notes
        for component, state, observation in check_answers(answers):
            if observation or state in ("issue", "critical", "pending"):
                detail += f"\n{component}: {CHECK_STATES[state]}."
                if observation:
                    detail += f" {observation}"
        equipment_rows.append((f"Inspección {identifier:05d} · {reviewed}", "", detail))
    event_rows = [
        (f'{n["event_day"]} · {n["category"]}', "", f'{names.get(n["activity_id"], "Novedad general")}: {n["notes"]}')
        for n in period_events
    ]
    conclusions = [("Balance de seguimiento", "", f"{len(delayed)} actividades rezagadas o vencidas al cierre y {open_alerts} alertas críticas de equipos vigentes.")]
    if delayed:
        conclusions.append(("Actividades rezagadas o vencidas", "", " · ".join(delayed)))
    conclusions.extend(("Concepto de seguimiento", "", WORK_CONCEPTS[code][1]) for code in concepts)
    if note:
        conclusions.append(("Concepto adicional", "", note))
    sections = [
        ("01 · Resumen ejecutivo", summary),
        ("02 · Obra: programación y cortes", work_rows or [("Actividades", "", "Sin actividades programadas.")]),

        ("03 · Equipos: inspecciones y novedades", equipment_rows or [("Registros", "", "Sin inspecciones ni alertas aplicables al periodo.")]),
        ("04 · Novedades de Obra", event_rows or [("Registros", "", "Sin novedades de Obra en el periodo.")]),
        ("05 · Concepto ejecutivo y seguimiento", conclusions),
    ]
    if issued_by != ADMIN_USERNAME:
        summary[1:3] = [("Registros del periodo","",f"Cortes registrados: {len(period_cuts)}. Novedades de obra: {len(period_events)}.")]
        conclusions[0] = ("Balance de obra","",f"Actividades rezagadas o vencidas al cierre: {len(delayed)}.")
        sections = sections[:2]+[("03 · Novedades de obra",sections[3][1]),("04 · Seguimiento",conclusions)]
    photo = admin_report_signature(issued_by) if issued_by == ADMIN_USERNAME else None
    return checklist_pdf(f"Periodo: {start} a {end}", None, sections, executive=True,
                         signature_image=pdf_jpeg(photo) if photo else None)


# Only static, public assets belong in this cache. Forms, photos and reports stay private.
PUBLIC_ASSETS = {}


def public_asset(ext, mime, content, compressible=True):
    route = "/assets/" + sha256(content).hexdigest()[:24] + "." + ext
    zipped = gzip_compress(content, compresslevel=9, mtime=0) if compressible else None
    PUBLIC_ASSETS[route] = (mime, content, zipped)
    return route




BRAND_JPEG = b64decode(LOCONSTRUIMOS_LOGO_BASE64)
BRAND_URL = public_asset("jpg", "image/jpeg", BRAND_JPEG, False)
STYLE_URL = public_asset("css", "text/css; charset=utf-8", STYLE.encode())



class AppHandler(BaseHTTPRequestHandler):
    def accepts_gzip(self):
        encodings = self.headers.get("Accept-Encoding", "").lower().split(",")
        return any(fullmatch(r"gzip(?:\s*;\s*q=(?:1(?:\.0*)?|0?\.[0-9]*[1-9][0-9]*))?", item.strip())
                   for item in encodings)

    def send_asset(self, path, include_body):
        mime, raw, gz = PUBLIC_ASSETS[path]
        encoded = gz is not None and self.accepts_gzip()
        payload = gz if encoded else raw
        self.send_response(200)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Cache-Control", "public, max-age=31536000, immutable")
        self.send_header("Vary", "Accept-Encoding")
        self.send_header("X-Content-Type-Options", "nosniff")
        if encoded:
            self.send_header("Content-Encoding", "gzip")
        self.end_headers()
        if include_body:
            self.wfile.write(payload)


    def send_error(self, code, message=None, explain=None):
        if code == 403 and hasattr(self, "headers"):
            logged_in = self.server.accounts.current_user(self.session_token())
            text = ("Tu cuenta no tiene acceso a esta sección o cambió la sesión. Vuelve a abrir el módulo desde Inicio."
                    if logged_in else "Tu sesión terminó. Inicia sesión para continuar.")
            self.send_page(403, "Acceso restringido",
                           f'<section class="module"><p role="alert">{text}</p><a class="back" href="/">{"Ir al inicio" if logged_in else "Iniciar sesión"}</a></section>',
                           include_body=self.command!="HEAD")
            return
        super().send_error(code,message,explain)

    def do_GET(self):
        self.respond(include_body=True)

    def do_HEAD(self):
        self.respond(include_body=False)

    def session_token(self):
        cookie = SimpleCookie()
        try:
            cookie.load(self.headers.get("Cookie", ""))
        except CookieError:
            return ""
        entry = cookie.get("obra_session")
        return entry.value if entry else ""

    def redirect(self, path, token=None):
        self.send_response(303)
        self.send_header("Location", path)
        self.send_header("Cache-Control", "no-store")
        if token is not None:
            lifetime = SESSION_SECONDS if token else 0
            self.send_header(
                "Set-Cookie",
                f"obra_session={token}; Path=/; Max-Age={lifetime}; HttpOnly; SameSite=Strict" + ("; Secure" if PUBLIC_ORIGIN else ""),
            )
        self.send_header("Content-Length", "0")
        self.end_headers()

    def send_page(self, status, title, content, include_body=True, login=False):
        token = self.session_token()
        username = self.server.accounts.current_user(token) if not login else None
        path = urlsplit(self.path).path.rstrip("/") or "/"
        navigation, account = app_navigation(username, token, path) if username else ("", "")
        concrete = not login and (path == "/concreto" or path.startswith("/concreto/"))
        body = page(title, content, navigation, account, login, concrete=concrete).encode("utf-8")
        use_gzip = self.accepts_gzip()
        if use_gzip:
            body = gzip_compress(body, compresslevel=6, mtime=0)
        self.send_response(status)
        self.send_header("Vary", "Accept-Encoding")
        if use_gzip:
            self.send_header("Content-Encoding", "gzip")
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.end_headers()
        if include_body:
            self.wfile.write(body)

    def login_page(self, include_body=True, failed=False, photo_path=""):
        message = (
            '<p class="error" role="alert">Usuario o contraseña incorrectos.</p>'
            if failed else ""
        )
        content = f"""
<div class="login">
<p>Ingresa con tu cuenta para abrir el panel de trabajo.</p>
{message}
<form method="post" action="/ingresar">
<input type="hidden" name="volver_foto" value="{escape(photo_path, quote=True)}">
<label for="login-user">Usuario
<input id="login-user" name="usuario" autocomplete="username" autocapitalize="none" maxlength="40" required></label>
<div class="password-field">
<label for="login-password">Contraseña</label>
<div class="password-wrap">
<input id="login-password" name="contrasena" type="password" autocomplete="current-password" maxlength="128" aria-describedby="login-caps" required>
<button class="password-toggle" id="login-toggle" type="button" aria-label="Mostrar u ocultar contraseña" aria-pressed="false" aria-controls="login-password" title="Mostrar contraseña" hidden>
<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" aria-hidden="true"><path d="M2 12s3.6-6 10-6 10 6 10 6-3.6 6-10 6S2 12 2 12Z"/><circle cx="12" cy="12" r="2.5"/><path class="eye-slash" d="m4 4 16 16"/></svg>
</button>
</div>
</div>
<p id="login-caps" class="caps-warning" role="status" hidden>Bloq Mayús está activado.</p>
<button class="login-submit" type="submit">Ingresar</button>
</form>
</div>
<script>
(() => {{
  const password = document.getElementById('login-password');
  const toggle = document.getElementById('login-toggle');
  const caps = document.getElementById('login-caps');
  toggle.hidden = false;
  toggle.addEventListener('click', () => {{
    const visible = password.type === 'password';
    password.type = visible ? 'text' : 'password';
    toggle.setAttribute('aria-pressed', String(visible));
    toggle.title = visible ? 'Ocultar contraseña' : 'Mostrar contraseña';
  }});
  const showCaps = event => {{
    caps.hidden = !(event.getModifierState && event.getModifierState('CapsLock'));
  }};
  password.addEventListener('keydown', showCaps);
  password.addEventListener('keyup', showCaps);
  password.addEventListener('blur', () => {{ caps.hidden = true; }});
}})();
</script>
"""
        self.send_page(401 if failed else 200, "Iniciar sesión", content, include_body, login=True)

    def inspection_session_retry(self, key, form, token, username):
        form.pop("firma", None)
        if username:
            message = "La sesión cambió. Conservamos el checklist en esta pantalla. Vuelve a escribir tu contraseña y guarda."
        else:
            message = "La sesión venció. Conservamos el checklist en esta pantalla para que puedas volver a firmarlo."
        content = equipment_detail(key, token if username else "", username, message, error=True, values=form)
        self.send_page(409, EQUIPMENT[key][0], content)

    def do_POST(self):
        path = urlsplit(self.path).path

        work_action = fullmatch(r"/obra/(actividad|corte|novedad|acabados)", path)
        equipment_action = fullmatch(r"/equipos/([a-z-]+)/(inspecciones|cerrar|editar|eliminar)", path)
        if path not in ("/ingresar","/salir","/usuarios") and not equipment_action and not work_action:
            self.send_error(404)
            return
        origin = self.headers.get("Origin")
        host, port = self.server.server_address
        allowed_origins = (PUBLIC_ORIGIN,) if PUBLIC_ORIGIN else (f"http://{host}:{port}", f"http://localhost:{port}")
        if origin and origin not in allowed_origins:
            self.send_error(403)
            return
        length = self.headers.get("Content-Length", "")
        if not length.isascii() or not length.isdecimal() or len(length) > 8:
            self.send_error(400)
            return
        if int(length) > (1_600_000 if path == FINISH_PATH else 800_000 if equipment_action else 120_000 if path == "/usuarios" else 16384):
            self.send_error(413)
            return
        if self.headers.get_content_type() != "application/x-www-form-urlencoded":
            self.send_error(415)
            return
        try:
            # El diseño incluye sesión, nombre, resistencia y una entrada por material.
            # El formulario de administración añade el campo de acción.
            limit = 180 if equipment_action else 16 if work_action else 8
            form = parse_qs(self.rfile.read(int(length)).decode("utf-8"), max_num_fields=limit)
        except ValueError:
            self.send_error(400)
            return
        previous_token = self.session_token()
        accounts = self.server.accounts

        if work_action:
            username = accounts.current_user(previous_token)
            submitted = form.get("sesion", [""])[0]
            if (not username or "/obra" not in MODULE_ACCESS[role_of(username)]
                or not compare_digest(previous_token.encode(), submitted.encode())):
                self.send_error(403)
                return
            if path == FINISH_PATH:
                try:
                    identifier = finish_save(form, username)
                except ValueError as error:
                    query = {"id":form["registro"]} if form.get("registro") else {"nueva":["1"]}
                    self.send_page(400,"Inspección de acabados",finish_page(previous_token,query,str(error)))
                    return
                self.redirect(f"{FINISH_PATH}?id={identifier}")
                return
            action = work_action[1]
            try:
                save_work(form, action)
            except ValueError as error:
                today = concrete_today()
                identifier = form.get("id", [""])[0]
                editing = int(identifier) if fullmatch(r"[0-9]{1,18}", identifier) else None
                content = work_dashboard(previous_token, today[:8] + "01", today, error=str(error),
                                         editing=editing, values=form if action == "actividad" else None)
                self.send_page(400, "Actividades de Obra", content)
                return
            self.redirect("/obra?guardado=1")
            return
        if equipment_action:
            key, action = equipment_action.groups()
            username = accounts.current_user(previous_token)
            submitted = form.get("sesion", [""])[0]
            if key not in EQUIPMENT:
                self.send_error(404)
                return
            has_access = username and accounts.permits_machine(username,key)
            valid_token = compare_digest(previous_token.encode(), submitted.encode())
            if not username:
                self.send_error(403)
                return
            if action == "inspecciones" and has_access and not valid_token:
                self.inspection_session_retry(key, form, previous_token, username)
                return
            if not has_access or not valid_token or (action != "inspecciones" and username != ADMIN_USERNAME):
                self.send_error(403)
                return
            try:
                if action == "cerrar":
                    close_alert(key, form, username)
                else:
                    password = form.pop("firma", [""])[0]
                    if not accounts.verify_password(username, password):
                        raise ValueError("La contraseña de la firma es incorrecta o está vacía. Revisa tus datos e inténtalo de nuevo.")
                    if accounts.current_user(previous_token) != username:
                        self.inspection_session_retry(key, form, "", None)
                        return
                    if action == "inspecciones":
                        save_inspection(key, form, username)
                    else:
                        revise_inspection(key, form, username, action)
            except ValueError as error:
                content = equipment_detail(key, previous_token, username, str(error), error=True, values=form if action=="inspecciones" else None)
                self.send_page(400, EQUIPMENT[key][0], content)
                return
            self.redirect(f"/equipos/{key}?guardado={action}")
            return

        if path == "/usuarios":
            submitted = form.get("sesion", [""])[0]
            if (accounts.current_user(previous_token) != ADMIN_USERNAME
                or not compare_digest(previous_token.encode(), submitted.encode())):
                self.send_error(403)
                return
            username = form.get("usuario", [""])[0].strip().lower()
            password = form.get("contrasena", [""])[0]
            try:
                if form.get("accion"):
                    if form["accion"] == ["area"]:
                        accounts.configure_area(username,form.get("area",[""])[0],password,form.get("equipo",[""])[0])
                    else:
                        raise ValueError("Acción no disponible.")
                    self.redirect("/usuarios?actualizado=1")
                    return
                accounts.create_operator(username, password, form.get("firma_laboratorista", [""])[0],form.get("area",[""])[0],form.get("equipo",[""])[0])
            except ValueError as error:
                self.send_page(400, "Usuarios", users_page(accounts, previous_token, error=str(error)))
                return
            self.redirect("/usuarios?creado=1")
            return

        if path == "/salir":
            submitted_token = form.get("sesion", [""])[0]
            if not previous_token or not compare_digest(
                previous_token.encode("utf-8"), submitted_token.encode("utf-8")
            ):
                self.send_error(403)
                return
            accounts.logout(previous_token)
            self.redirect("/ingresar", "")
            return

        username = form.get("usuario", [""])[0].strip().lower()
        password = form.get("contrasena", [""])[0]
        client = self.headers.get("X-Forwarded-For", "").split(",")[-1].strip() or self.client_address[0]
        if not accounts.allow_login(client) or not LOGIN_SLOTS.acquire(blocking=False):
            self.send_error(429, "Intenta de nuevo en un momento")
            return
        try:
            token = accounts.login(username, password, previous_token)
        finally:
            LOGIN_SLOTS.release()
        target = ""
        if token is None:
            self.login_page(failed=True, photo_path=target)
            return
        user = accounts.current_user(token)
        if role_of(user) == "concreto":
            accounts.logout(token)
            return self.send_error(403,"Acceso exclusivo de CTR Concreto")
        landing = {"obra":"/obra","equipos":"/equipos","sst":"/sst"}.get(role_of(user),"/")
        if landing == "/equipos":
            landing = EQUIPMENT_HUB
        self.redirect(target or landing, token)

    def respond(self, include_body):
        path = urlsplit(self.path).path.rstrip("/") or "/"
        if path in PUBLIC_ASSETS:
            return self.send_asset(path,include_body)
        if path in ("/favicon.png", "/favicon.ico"):
            self.send_response(200)
            self.send_header("Content-Type", "image/png")
            self.send_header("Content-Length", str(len(FAVICON_PNG)))
            self.send_header("Cache-Control", "public, max-age=86400")
            self.end_headers()
            if include_body:
                self.wfile.write(FAVICON_PNG)
            return
        if path == "/healthz":
            self.send_response(200)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", "2")
            self.end_headers()
            if include_body:
                self.wfile.write(b"OK")
            return
        token = self.session_token()
        username = self.server.accounts.current_user(token)
        if path == "/concreto" or path.startswith("/concreto/"):
            return self.send_error(404)
        if not username:
            if path == "/ingresar":
                self.login_page(include_body)
            else:
                self.redirect("/ingresar")
            return
        if path == "/sesion-activa":
            payload=json.dumps(dict(usuario=username,sesion=token,equipo=self.server.accounts.assigned_machine(username))).encode()
            self.send_response(200)
            self.send_header("Content-Type","application/json")
            self.send_header("Cache-Control","private, no-store")
            self.send_header("Content-Length",str(len(payload)))
            self.end_headers()
            if include_body:
                self.wfile.write(payload)
            return
        if path == "/ingresar":
            self.redirect("/")
            return

        allowed = allowed_modules(username)
        # Keep existing inspection and PDF links while checking the assigned trade.
        tool_route = path.startswith("/equipos/") and path.split("/")[2] in HAND_CATALOG
        module_path = "/herramientas" if tool_route else path
        if any((module_path == route or module_path.startswith(route+"/")) and route not in allowed for route in MODULES):
            self.send_error(403)
            return

        status = 200
        if path == "/usuarios":
            title = "Usuarios"
            if username == ADMIN_USERNAME:
                saved = urlsplit(self.path).query == "creado=1"
                content = users_page(self.server.accounts, token, saved=saved, updated=urlsplit(self.path).query == "actualizado=1")
            else:
                status = 403
                content = '<p>Esta pantalla está reservada para el administrador.</p><a href="/">Volver al inicio</a>'
        elif path in ("/sst","/sst/pdf") and username == "sst" and "/sst" in allowed:
            day=parse_qs(urlsplit(self.path).query).get("fecha",[""])[0]
            if (day or path.endswith("/pdf")) and not valid_fundida_day(day):
                self.send_error(400,"Fecha invalida")
                return
            if path.endswith("/pdf"):
                pdf=sst_pdf(day)
                if not pdf:
                    self.send_error(404,"Sin inspecciones para esta fecha")
                    return
                self.send_response(200)
                self.send_header("Content-Type","application/pdf")
                self.send_header("Content-Disposition",f'attachment; filename="Preoperacionales-SST-{day}.pdf"')
                self.send_header("Cache-Control","private, no-store")
                self.send_header("Content-Length",str(len(pdf)))
                self.end_headers()
                if include_body:
                    self.wfile.write(pdf)
                return
            title,content="Seguimiento SST",sst_page(day)
        elif path == "/equipos" and path in allowed:
            title, content = "Equipo", equipment_overview(None if username == ADMIN_USERNAME else self.server.accounts.assigned_machine(username))
        elif path == "/herramientas" and path in allowed:
            assigned = None if username == ADMIN_USERNAME else self.server.accounts.assigned_machine(username)
            title, content = "Herramientas", equipment_overview(assigned, tools=True)
        elif path.startswith("/equipos/") and ("/equipos" in allowed or tool_route):
            if not self.server.accounts.permits_machine(username,path.split("/")[2]):
                self.send_error(403)
                return
            pdf_route = fullmatch(r"/equipos/([a-z-]+)/pdf/([0-9]{1,18})", path)
            if pdf_route:
                key, identifier = pdf_route.groups()
                pdf = inspection_pdf(key, int(identifier)) if key in EQUIPMENT else None
                if pdf is None:
                    self.send_error(404)
                    return
                self.send_response(200)
                self.send_header("Content-Type", "application/pdf")
                self.send_header("Content-Disposition", f'attachment; filename="checklist-{key}-{identifier}.pdf"')
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(pdf)))
                self.end_headers()
                if include_body:
                    self.wfile.write(pdf)
                return
            key = path[len("/equipos/"):]
            if key in EQUIPMENT:
                title = EQUIPMENT[key][0]
                feedback = {"inspecciones":"Inspección firmada y guardada.", "cerrar":"Alerta cerrada.", "editar":"Corrección guardada en auditoría.", "eliminar":"Inspección retirada del historial."}.get(parse_qs(urlsplit(self.path).query).get("guardado",[""])[0],"")
                day = parse_qs(urlsplit(self.path).query).get("dia", [""])[0]
                if not fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", day):
                    day = ""
                content = equipment_detail(key, token, username, feedback, day=day, editing=parse_qs(urlsplit(self.path).query).get("editar",[""])[0])
            else:
                status, title = 404, "Equipo no encontrado"
                content = '<a class="back" href="/equipos">Volver a Equipos</a>'
        elif path == FINISH_PATH:
            title, content = "Inspección de acabados", finish_page(token,parse_qs(urlsplit(self.path).query))
        elif path in ("/obra", "/obra/informe/pdf"):
            if "/obra" not in allowed:
                self.send_error(403)
                return
            query = parse_qs(urlsplit(self.path).query)
            today = concrete_today()
            start = query.get("desde", [today[:8] + "01"])[0]
            end = query.get("hasta", [today])[0]
            if not valid_fundida_day(start) or not valid_fundida_day(end) or end < start:
                self.send_page(400, "Actividades de Obra", work_dashboard(token, today[:8] + "01", today,
                               error="Selecciona un periodo válido."), include_body)
                return
            concepts = list(dict.fromkeys(query.get("conceptos", [])))
            note = query.get("nota", [""])[0].strip()
            if len(note) > 800 or any(code not in WORK_CONCEPTS for code in concepts):
                self.send_error(400, "Concepto invalido")
                return
            if path.endswith("/pdf"):
                report = work_executive_report(start, end, concepts, note, username)
                self.send_response(200)
                self.send_header("Content-Type", "application/pdf")
                self.send_header("Content-Disposition", f'attachment; filename="informe-obra-{start}-a-{end}.pdf"')
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(report)))
                self.end_headers()
                if include_body:
                    self.wfile.write(report)
                return
            editing = query.get("editar", [""])[0]
            editing = int(editing) if fullmatch(r"[0-9]{1,18}", editing) else None
            title, content = "Actividades de Obra", work_dashboard(token, start, end, query.get("guardado"), editing=editing, report_choices=concepts, report_note=note)

        elif path in ("/", EQUIPMENT_HUB):
            inside = path == EQUIPMENT_HUB
            cards = "".join(
                f'<a class="card interactive-card" href="{route}" data-module="{route[1:]}">'
                f'<span class="card-art">{module_art(route[1:])}</span>'
                f'<span class="card-copy"><strong>{name}</strong><span>{MODULE_DESCRIPTIONS[route]}</span></span>'
                f'<span class="card-action">Abrir {name}</span></a>'
                for route, (name, _) in MODULES.items()
                if route in allowed and (route in EQUIPMENT_SECTIONS) == inside
            )
            title = MODULES[EQUIPMENT_HUB][0] if inside else "Panel de trabajo"
            content = f'<nav class="dashboard-grid" aria-label="Módulos">{cards}</nav>'
            if inside:
                content = '<a class="back" href="/">← Inicio</a>' + content
        else:
            module = MODULES.get(path)
            if module and path not in allowed:
                status = 403
                title = "Acceso restringido"
                description = "Tu perfil no tiene permiso para abrir este módulo."
            elif module:
                title = module[0]
                description = "Módulo listo para incorporar sus funciones."
            else:
                status = 404
                title = "Página no encontrada"
                description = "Revisa la dirección o vuelve al panel de trabajo."
            content = (
                f'<div class="module"><p>{description}</p>'
                '<a href="/">Volver al inicio</a></div>'
            )
        self.send_page(status, title, content, include_body)


def main():
    hosted = bool(environ.get("PORT"))
    if hosted and not PUBLIC_ORIGIN.startswith("https://"):
        raise SystemExit("Define PUBLIC_ORIGIN con la URL HTTPS de la aplicación.")
    port = int(environ.get("PORT", "8001"))
    host = "0.0.0.0" if hosted else "127.0.0.1"
    password = environ.get("OBRA_ADMIN_PASSWORD")
    if not 12 <= len(password or "") <= 128:
        raise SystemExit("Configura OBRA_ADMIN_PASSWORD con una contraseña de 12 a 128 caracteres.")
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    with ThreadingHTTPServer((host, port), AppHandler) as server:
        server.accounts = Accounts(admin_password=password)

        init_equipment()
        init_work()
        server.accounts.new_credentials.clear()
        print(f"Gestión de Obra: {PUBLIC_ORIGIN or f'http://{host}:{port}'}", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    try:
        main()
    except OSError as error:
        raise SystemExit(f"No se pudo iniciar Gestión de Obra: {error}")
