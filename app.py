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
ADMIN_USERNAME = "admin"
PUBLIC_ORIGIN = (environ.get("PUBLIC_ORIGIN") or environ.get("RENDER_EXTERNAL_URL") or "").rstrip("/")
LOGIN_SLOTS = BoundedSemaphore(3)
LEGACY_ADMIN = "administrativo"

# LOC-FM codes are reserved exclusively for machinery/equipment pre-operational formats.
# Other operational records and generated reports do not carry LOC-FM numbering.
DOC_CODES = {
    "domat": "LOC-FM-117",
}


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
            existing_operator = connection.execute(
                "SELECT 1 FROM users WHERE username = 'operativo'"
            ).fetchone()
            if not existing_operator:
                password = token_urlsafe(18)
                salt = token_bytes(16)
                connection.execute(
                    "INSERT INTO users (username, salt, password_hash) VALUES (?, ?, ?)",
                    ("operativo", salt, password_hash(password, salt)),
                )
                self.new_credentials["operativo"] = password

            for area in ("concreto", "equipos", "obra", "sst"):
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
        if username in (ADMIN_USERNAME, LEGACY_ADMIN) or area not in ("concreto","equipos","obra","sst"):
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
            if old and old[0] != area:
                with connect(SAMPLES_DB) as samples:
                    samples.execute("DELETE FROM concrete_assignments WHERE username=?", (username,))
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

    def create_operator(self, username, password, signature="", area="concreto", machine=""):
        machine = self.validate_machine(area, machine)
        if area not in ("concreto","equipos","obra") or username == "sst":
            raise ValueError("Selecciona el área de trabajo.")
        if not fullmatch(r"[a-z0-9][a-z0-9_.-]{2,39}", username):
            raise ValueError("Usa entre 3 y 40 caracteres: letras sin tilde, números, punto, guion o guion bajo.")
        if username in (ADMIN_USERNAME, LEGACY_ADMIN):
            raise ValueError("Este nombre de usuario está reservado.")
        if not 8 <= len(password) <= 128 or not password.strip():
            raise ValueError("Usa una contraseña de entre 8 y 128 caracteres.")
        if area != "concreto":
            signature = ""
        if signature:
            if len(signature) > 80_000:
                raise ValueError("La firma es demasiado grande. Borra el recuadro y dibújala nuevamente.")
            checked_photo(signature)
            _, width, height, _ = pdf_jpeg(signature)
            if width > 640 or height > 240:
                raise ValueError("La firma supera las dimensiones permitidas.")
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
    "/concreto": ("Concreto", "◈"),
    "/obra": ("Actividades de Obra", "▥"),
    "/obra/acero": ("Supervisión de Acero", "⚒"),
    EQUIPMENT_HUB: ("Herramienta y equipos", "⚙"),
    "/herramientas": ("Herramientas", "⚒"),
    "/equipos": ("Equipo", "⚙"),
    "/sst": ("Preoperacionales SST", "✓"),
}

MODULE_DESCRIPTIONS = {
    EQUIPMENT_HUB: "Accede a los preoperacionales, el historial y las alertas.",
    "/sst": "Consulta las inspecciones por fecha y descarga el PDF diario de equipos y herramientas.",
    "/concreto": "Registra muestras, asentamientos y evidencia de la planta en obra.",
    "/herramientas": "Preoperacionales de herramientas de mano por oficio.",
    "/equipos": "Consulta el estado de los equipos, completa checklists y revisa alertas.",
    "/obra": "Programa actividades, registra cortes y consolida informes de obra.",
    "/obra/acero": "Inspecciona armaduras y registra su conformidad antes de la fundida.",
}

MODULE_ACCESS = {
    "sst": frozenset({"/sst"}),
    "administrativo": frozenset(MODULES) - {"/sst"},
    "concreto": frozenset({"/concreto"}),
    "obra": frozenset({"/obra", "/obra/acero"}),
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
.work-gantt { min-width:1020px; padding-right:3rem; }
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
    # Submodules such as obra/acero reuse the parent module illustration.
    if key not in MODULE_ART and "/" in key:
        key = key.split("/", 1)[0]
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


FAVICON_PNG = b64decode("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")


from contextvars import ContextVar
import colorsys
import re

# A request-local selection keeps concurrent PDF exports independent.
REPORT_CTR = ContextVar("report_ctr", default=False)
def blue_css(source):
    def recolor(m):
        raw=m[1]
        rgb=''.join(c*2 for c in raw) if len(raw)==3 else raw[:6]
        h,l,s=colorsys.rgb_to_hls(*(int(rgb[i:i+2],16)/255 for i in (0,2,4)))
        if not 8<=h*360<=49 or s<.12:
            return m[0]
        values=colorsys.hls_to_rgb(203/360,l if l<.8 else max(.78,l-.012),min(.95,s))
        return '#'+''.join('%02x'%round(255*v) for v in values)+raw[6:]
    return re.sub(r'#([a-fA-F0-9]{8}|[a-fA-F0-9]{6}|[a-fA-F0-9]{3})\b',recolor,source)

def report_picker():
    return f"""<aside class="format-choice"><label>Logo de informes
    <select id="report-brand" data-ctr="{CTR_URL}" data-loc="{BRAND_URL}">
    <option value="loc">Loconstruimos · Naranja</option>
    <option value="ctr" {'selected' if REPORT_CTR.get() else ''}>CTR · Azul</option></select></label>
    <small>Predeterminado 2027 · Loconstruimos</small></aside>
    <script>
    (()=>{{
      const field=document.getElementById('report-brand');
      function refresh(){{
        const ctr=field.value==='ctr';
        document.body.classList.toggle('ctr-output',ctr);
        document.getElementById('loc-print').href=ctr?'{CTR_PRINT_URL}':'{LOC_STYLE_URL}';
        document.querySelectorAll('img.format-logo').forEach(img=>{{
          img.src=field.dataset[field.value];img.alt=ctr?'CTR':'Loconstruimos.co';
        }});
      }}
      field.addEventListener('change',()=>{{
        document.cookie='obra_format='+field.value+'; Path=/; SameSite=Strict'+(location.protocol==='https:'?'; Secure':'');
        refresh();
      }});
      document.addEventListener('DOMContentLoaded',refresh);
      window.addEventListener('pageshow',()=>{{
        field.value=document.cookie.split('; ').includes('obra_format=ctr')?'ctr':'loc';refresh();
      }});
    }})();
    </script>"""

def report_colors(cmd):
    palette={b'1 0.94 0.84':b'0.86 0.94 1',b'0.95 0.49 0.04':b'0.04 0.47 0.78',
        b'0.48 0.22 0.03':b'0.06 0.29 0.47',b'0.27 0.13 0.03':b'0.05 0.18 0.28',
        b'0.79 0.58 0.37':b'0.56 0.75 0.88',b'1 0.89 0.74':b'0.78 0.90 1',
        b'1 0.97 0.92':b'0.94 0.98 1'}
    for color,blue in palette.items():
        cmd=cmd.replace(color+b' rg',blue+b' rg').replace(color+b' RG',blue+b' RG')
    return cmd

def loconstruimos_logo(css_class):
    if css_class in ("site-logo","checklist-logo"):
        if css_class=="checklist-logo": return f'<img class="checklist-logo" style="width:90px" src="{CTR_URL}" alt="CTR">'
        return f'<img class="site-logo" src="{CTR_URL}" alt="CTR">'
    if REPORT_CTR.get():
        return f'<img class="{css_class} format-logo" src="{CTR_URL}" alt="CTR">'

    return f'<img class="{css_class} format-logo" src="{BRAND_URL}" alt="Loconstruimos.co">'


MONTHS_CO = "Enero Febrero Marzo Abril Mayo Junio Julio Agosto Septiembre Octubre Noviembre Diciembre".split()
DATE_CO = re.compile(r"(?<![\w-])(?:(20\d\d)-(\d\d)-(\d\d)|(\d\d)[/-](\d\d)[/-](20\d\d))(?!\d)")
TIME_CO = re.compile(r"(?<![\d:])([01]\d|2[0-3]):([0-5]\d)(?::[0-5]\d)?(?![\d:]|\s*[ap]\.m)",re.I)


def display_co(value):
    def calendar_day(m):
        y,month,d,dd,mm,yy=m.groups()
        try:
            day=date(int(y or yy),int(month or mm),int(d or dd))
        except ValueError:
            return m[0]
        return f"{day.day} de {MONTHS_CO[day.month-1]} de {day.year}"
    def clock(m):
        h=int(m[1])
        return f"{h%12 or 12:02}:{m[2]} {'a.m' if h<12 else 'p.m'}"
    value=re.sub(r"(?<![\w-])(20\d\d-\d\d-\d\d) (\d\d:\d\d)",r"\1    Hora: \2",value)
    return TIME_CO.sub(clock,DATE_CO.sub(calendar_day,value))


DATE_UI = r"""
<script>
function displayCO(text){
  const months="Enero Febrero Marzo Abril Mayo Junio Julio Agosto Septiembre Octubre Noviembre Diciembre".split(" ");
  return text.replace(/(^|[^\w-])(20\d\d-\d\d-\d\d) (\d\d:\d\d)/g,'$1$2  Hora: $3').replace(/(^|[^\w-])(?:(20\d\d)-(\d\d)-(\d\d)|(\d\d)[/-](\d\d)[/-](20\d\d))(?!\d)/g,
    (v,p,y,m,d,dd,mm,yy)=>{
      const dt=new Date(Date.UTC(+(y||yy),+(m||mm)-1,+(d||dd)));
      return dt.getUTCDate()===+(d||dd)&&months[+(m||mm)-1]?p+(+(d||dd))+' de '+months[+(m||mm)-1]+' de '+(y||yy):v;
    }).replace(/(^|[^\d:])([01]\d|2[0-3]):([0-5]\d)(?::[0-5]\d)?(?![\d:]|\s*[ap]\.m)/gi,
      (_,p,h,m)=>p+String(+h%12||12).padStart(2,'0')+':'+m+(+h<12?' a.m':' p.m'));
}
document.addEventListener('DOMContentLoaded',()=>{
  function formatNode(node){
    if(node.nodeType===3){
      if(!/[0-9][:\/-][0-9]/.test(node.data)||node.parentElement?.closest('script,style,textarea,option,code,svg,[contenteditable]'))return;
      const result=displayCO(node.data);
      if(result!==node.data)node.data=result;
    }else if(node.nodeType===1){
      const walk=document.createTreeWalker(node,NodeFilter.SHOW_TEXT);
      while(walk.nextNode())formatNode(walk.currentNode);
    }
  }
  formatNode(document.body);
  document.title=displayCO(document.title);
  new MutationObserver(changes=>{
    for(const change of changes){
      if(change.type==='characterData')formatNode(change.target);
      else change.addedNodes.forEach(formatNode);
    }
  }).observe(document.body,{childList:true,subtree:true,characterData:true});
  for(const input of document.querySelectorAll('input[type=date],input[type=time]')){
    const view=document.createElement('span');
    view.className='co-display';
    const container=document.createElement('span');
    container.className='co-picker';
    input.before(container);container.append(input,view);
    const update=()=>{view.textContent=displayCO(input.value);container.classList.toggle('has-date',!!input.value)};
    input.addEventListener('input',update);
    input.addEventListener('change',update);
    input.form?.addEventListener('reset',()=>requestAnimationFrame(update));
    update();
  }
});
</script>
<style>
.co-picker{position:relative;display:block;min-width:0}
.co-display{display:none;pointer-events:none}
@media screen{
.co-picker.has-date:not(:focus-within) input{opacity:0;position:absolute;inset:0;width:100%;height:100%;margin:0;cursor:pointer}
.co-picker.has-date:not(:focus-within) .co-display{display:block;background:white;border:1px solid #dec8ae;padding:.56em;border-radius:.45em;color:#422909;line-height:1.3}
}
@media print{.co-picker.has-date input{display:none!important}.co-picker.has-date .co-display{display:block}}
</style>
"""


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
{DATE_UI}
<title>{title} | Gestión de Obra</title>
<link rel="icon" type="image/webp" href="{CTR_URL}">
<meta name="apple-mobile-web-app-title" content="Gestión de Obra">
<link rel="apple-touch-icon" sizes="64x64" href="/favicon.png?v=2">
<link rel="stylesheet" href="{STYLE_URL}">
<link id="loc-print" rel="stylesheet" media="print" href="{LOC_STYLE_URL if not REPORT_CTR.get() else CTR_PRINT_URL}">
</head>
<body class="{body_class}">
{header}{navigation}{report_picker() if account else ""}
<main>{panel}</main>
</body>
</html>"""


SAMPLES_DB = DATA_DIR / "asentamientos.sqlite3"
PHOTO_PREFIX = "data:image/jpeg;base64,"
PHOTO_LIMITS = {"foto": 240 * 1024, "foto_extension": 240 * 1024, "foto_aire": 180 * 1024, "foto_temperatura": 180 * 1024}
PHOTO_ROUTE = r"/concreto/foto/([0-9]{1,18})/(foto|foto_extension|foto_aire|foto_temperatura)/([0-9a-f]{32})"
EDIT_PHOTO_ROUTE = PHOTO_ROUTE.replace("/concreto/foto/", "/concreto/editar-foto/")


def evidence_path(identifier, key, source):
    digest = sha256(source.encode()).hexdigest()[:32]
    return f"/concreto/foto/{identifier}/{key}/{digest}"


def edit_evidence_path(identifier, key, source):
    # References are bound to the saved record, photo field and content digest.
    return evidence_path(identifier, key, source).replace("/concreto/foto/", "/concreto/editar-foto/", 1)


def valid_photo_data(source):
    return bool(source and source.startswith(PHOTO_PREFIX) and len(source) <= 1_200_000
                and fullmatch(r"[A-Za-z0-9+/=]+", source[len(PHOTO_PREFIX):]))


def evidence_bytes(identifier, key, digest):
    with connect(SAMPLES_DB) as db:
        if key == "foto":
            row = db.execute("SELECT photo FROM samples WHERE id=? AND deleted_at IS NULL",(identifier,)).fetchone()
        elif key in PHOTO_LIMITS:
            row = db.execute("SELECT json_extract(metadata,?) FROM samples WHERE id=? AND deleted_at IS NULL",("$."+key,identifier)).fetchone()
        else:
            return None
    if not row:
        return None
    source = row[0]
    if not source or not compare_digest(sha256(source.encode()).hexdigest()[:32], digest):
        return None
    image = pdf_jpeg(source)
    return image[0] if image else None


SAMPLE_GROUPS = (
    ("Identificación y trazabilidad", (
        ("obra", "Obra o proyecto"),
        ("eje_alfabetico", "Eje alfabético"),
        ("eje_numerico", "Eje numérico"),
        ("codigo_muestra", "Código de muestra"),
        ("proveedor", "Identificación de la planta en obra"),
        ("vehiculo_descarga", "Vehículo de descarga"),
        ("lote", "Lote o bache"),
    )),
    ("Producción en obra", (
        ("mezcla", "Diseño de mezcla"),
        ("volumen", "Volumen del bache o vaciado (m³)"),
    )),
    ("Muestreo y ensayo", (
        ("punto_muestreo", "Punto de toma de la muestra"),
        ("hora_muestreo", "Hora de muestreo"),
        ("clima", "Condición climática"),
        ("objetivo", "Valor especificado"),
        ("tolerancia", "Tolerancia especificada"),
        ("forma", "Forma observada del asentamiento"),
    )),
    ("Moldeo en camisas y seguimiento", (
        ("cantidad_muestras", "Cantidad de muestras"),
        ("especimenes", "Códigos de las muestras"),
        ("dictamen", "Concepto del responsable sobre el asentamiento"),
        ("acciones", "Acciones, novedades y seguimiento"),
    )),
)
DISCHARGE_VEHICLES = ("Bache", "Bomba", "Autobomba", "Mixer")
LONG_SAMPLE_FIELDS = {"dictamen", "acciones", "especimenes"}
OTHER_TEST_FIELDS = (
    ("contenido_aire", "Contenido de aire (%)"),
    ("temperatura_concreto", "Temperatura del concreto (°C)"),
    ("temperatura_ambiente", "Temperatura ambiente (°C)"),
    ("otros_resultados", "Otros ensayos y resultados"),
)


def sample_photos(photo, metadata):
    if measurement_method(metadata) == "expansion":
        yield "foto", "Extensión · Diámetro 1" if metadata.get("diametro_1") else "Foto de extensión 1", photo
        yield "foto_extension", "Extensión · Diámetro 2" if metadata.get("diametro_2") else "Foto de extensión 2", metadata.get("foto_extension")
    else:
        yield "foto", "Foto de asentamiento", photo
    yield "foto_aire", "Foto del contenido de aire", metadata.get("foto_aire")
    yield "foto_temperatura", "Foto de temperatura", metadata.get("foto_temperatura")


def extension_calculation(reading, metadata):
    if metadata.get("diametro_1") and metadata.get("diametro_2"):
        return f"({metadata['diametro_1']} + {metadata['diametro_2']}) ÷ 2 = {measurement_label(reading, metadata)} cm"
    return ""


def additional_test_results(metadata):
    return [(label, metadata[key]) for key, label in OTHER_TEST_FIELDS if metadata.get(key)]



DESIGNATIONS = ("Jefe del Área", "Laboratorista", "Responsable del laboratorio", "Jefe de planta")
NORMS = {
    "NTC 396": "Determinación del asentamiento del concreto.",
    "NTC 5222": "Flujo libre por extensión del concreto autocompactante.",
    "NTC 550": "Elaboración y curado de especímenes de concreto en obra.",
    "NTC 3357": "Determinación de la temperatura del concreto fresco.",
    "NTC 1032": "Contenido de aire del concreto fresco por el método de presión.",
}
METHOD_NORMS = {"slump":"NTC 396", "expansion":"NTC 5222"}
TEST_NORMS = {"contenido_aire":"NTC 1032", "temperatura_concreto":"NTC 3357"}
TEST_PHOTOS = {"contenido_aire":"foto_aire", "temperatura_concreto":"foto_temperatura"}
SPECIMEN_NORM = "NTC 550"
AXES_ALPHA = tuple(f"Eje {letter}" for letter in "ABCDEFGHIJKLMNOPQRSTUVWXYZ") + tuple(
    f"Eje {chr(start)}-{chr(end)}"
    for start in range(ord("A"), ord("Z"))
    for end in range(start + 1, ord("Z") + 1)
)
AXES_NUMBER = (
    *(f"Eje {axis}" for axis in range(1, 100)),
    *(f"Eje {start}-{end}" for start in range(1, 99) for end in range(start + 1, 100)),
    "Eje 99-99",
)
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


def beam_axes(raw):
    axes = list(dict.fromkeys(code.strip().upper() for code in raw.split(",") if code.strip()))
    if any(not fullmatch("[A-Z][1-9][0-9]?", code) for code in axes):
        raise ValueError("Selecciona ejes de viga entre A1 y Z99.")
    return axes


SAMPLE_LOCATION_FIELDS = ("ejes_viga", "eje_alfabetico", "eje_numerico", "columna")
COMMON_SAMPLE = {*SAMPLE_LOCATION_FIELDS, "mezcla", "objetivo", "tolerancia"}


def assignment(username):
    with connect(SAMPLES_DB) as db:
        row = db.execute("SELECT designation FROM concrete_assignments WHERE username = ?", (username,)).fetchone()
    return row[0] if row else DESIGNATIONS[0 if username in (ADMIN_USERNAME, LEGACY_ADMIN) else 1]


def mix_resistance(name):
    with connect(SAMPLES_DB) as db:
        row = db.execute("SELECT resistance FROM concrete_designs WHERE name = ?", (name,)).fetchone()
    return row[0] if row else ""


DOSIS = {"cemento":"Cemento", "arena":"Arena", "grava":"Grava común 1 pulgada", "grava_fina":"Grava fina ½ pulgada", "agua":"Agua",
         "adiflow":"Adiflow H264", "adicontrol":"Adicontrol 142"}


def dose_fields(values):
    fields = []
    for key, label in DOSIS.items():
        raw = escape(values.get(key, [""])[0], quote=True)
        unit = "kg/m³" if key in ("cemento", "arena", "grava", "grava_fina") else "L/m³"
        fields.append(f'<label>{label} ({unit})<input inputmode="decimal" name="{key}" maxlength="11" value="{raw}" placeholder="0,00"></label>')
    return '<fieldset class="wide sample-form sample-group"><legend>Dosificación por m³</legend>' + "".join(fields) + """<label>Modo de cálculo<select data-mode><option value="mass">Ingresar cantidades</option><option value="ratio">Ajustar relaciones</option></select></label>
<label>Agregado total kg/m³<input data-r="total" type="number" min="0" step="any"></label>
<label>Agua/cemento<input data-r="wc" type="number" min="0" step="any"></label>
<label>Grava fina/agregado total<input data-r="fine" type="number" min="0" max="1" step="any"></label>
<label>Arena/agregado total<input data-r="sand" type="number" min="0" max="1" step="any"></label>
<label>Densidad Adiflow kg/L<input data-r="d1" type="number" min="0.001" step="any"></label>
<label>Adiflow % masa cemento<input data-r="p1" type="number" min="0" step="any"></label>
<label>Densidad Adicontrol kg/L<input data-r="d2" type="number" min="0.001" step="any"></label>
<label>Adicontrol % masa cemento<input data-r="p2" type="number" min="0" step="any"></label>
<p class="wide" data-status role="status"></p>
<script>(function(){const b=document.currentScript.closest('fieldset'),f=b.closest('form'),e=f.elements,m=b.querySelector('[data-mode]'),q=k=>b.querySelector('[data-r="'+k+'"]'),n=x=>Number(String(x.value).replace(',','.')),put=(x,v)=>x.value=Number.isFinite(v)?String(Math.round(v*10000)/10000):'',status=b.querySelector('[data-status]');const keys=['arena','grava','grava_fina','agua','adiflow','adicontrol'];function run(){const ratio=m.value==='ratio',c=n(e.cemento);keys.forEach(k=>e[k].readOnly=ratio);['total','wc','fine','sand','p1','p2'].forEach(k=>q(k).readOnly=!ratio);let a=n(e.arena),g=n(e.grava),h=n(e.grava_fina),t=a+g+h;let err='';if(ratio){t=n(q('total'));a=t*n(q('sand'));h=t*n(q('fine'));g=t-a-h;if(g< -0.00001||t<0||n(q('sand'))<0||n(q('fine'))<0){err='Las proporciones de arena y grava fina no pueden sumar más de 100%.';}else{put(e.arena,a);put(e.grava_fina,h);put(e.grava,Math.max(0,g));put(e.agua,c*n(q('wc')));}for(const [k,d,p] of [['adiflow','d1','p1'],['adicontrol','d2','p2']]){if(n(q(d))>0)put(e[k],c*n(q(p))/100/n(q(d)));else if(n(q(p))>0||n(e[k])>0)err='Ingresa la densidad real de los aditivos para calcular litros.';}}else{put(q('total'),t);put(q('wc'),c>0?n(e.agua)/c:NaN);put(q('sand'),t>0?a/t:NaN);put(q('fine'),t>0?h/t:NaN);for(const [k,d,p] of [['adiflow','d1','p1'],['adicontrol','d2','p2']])put(q(p),c>0&&n(q(d))>0?n(e[k])*n(q(d))*100/c:NaN);}status.textContent=err||(t>0?'Arena '+(a/t*100).toFixed(2)+'% · Grava común '+(g/t*100).toFixed(2)+'% · Grava fina '+(h/t*100).toFixed(2)+'%':'');q('sand').setCustomValidity(err);return !err;}b.addEventListener('input',run);b.addEventListener('change',run);f.addEventListener('submit',ev=>{if(!run()){ev.preventDefault();status.scrollIntoView();}});run();})();</script></fieldset>"""


def dose_summary(raw):
    items = json.loads(raw)
    return "".join(f'<div>{label} · {escape(items[key])} {"kg/m³" if key in ("cemento","arena","grava","grava_fina") else "L/m³"}</div>'
                   for key,label in DOSIS.items() if key in items)



DESIGN_FAMILIES = {"GRF":"Grouting fino","FC":"Fluido común","CN":"Convencional","PC":"Plástico común","OPC":"Outinord placa común","OPF":"Outinord Placa Fina","OMF":"Outinord muro fino","MR":"MR común","PL":"Plástico","OT":"Outinord","GR":"Grouting","CP":"Pobre o de limpieza","ES":"Estructural","NE":"No estructural","BO":"Bombeable","VD":"Vaciado directo","FL":"Fluido por slump","AR":"Alta resistencia","AD":"Alto desempeño","RT":"Resistencia temprana","BC":"Bajo calor de hidratación","MS":"Masivo","PV":"Pavimento","PF":"Prefabricados","RF":"Reforzado con fibras","AI":"Aire incorporado","LV":"Liviano","PS":"Pesado","RC":"Agregado reciclado","PH":"Proyectado vía húmeda","TS":"Tremie por slump","DP":"Decorativo o pigmentado","BP":"Baja permeabilidad","OS":"Otro por slump","AN":"Autonivelante","AC":"Autocompactante","AF":"Autocompactante con fibras","AL":"Autocompactante liviano","AA":"Autocompactante alta resistencia","TE":"Tremie por expansión","OE":"Otro por expansión"}
DESIGN_EXPANSION = ("AN","AC","AF","AL","AA","TE","OE")
DESIGN_AGES = {"28D":"28 días","A3D":"Acelerado a 3 días","A7D":"Acelerado a 7 días"}
DESIGN_ADDITIONS = {"MIC":"Microfibra","MAC":"Macrofibra","PIG":"Pigmento"}

def design_code_fields(values):
    def pick(key, choices, default):
        selected = values.get(key, [default])[0]
        return '<select name="'+key+'" required>' + ''.join('<option value="'+k+'"'+(' selected' if k==selected else '')+'>'+escape(k+' · '+v)+'</option>' for k,v in choices.items())+'</select>'
    psi=escape(values.get("design_psi",["4000"])[0],quote=True)
    slump=escape(values.get("design_slump",["7"])[0],quote=True)
    additions=''.join('<label><input type="checkbox" name="design_'+k+'" value="1"'+(' checked' if values.get("design_"+k)==["1"] else '')+'> '+v+'</label>' for k,v in DESIGN_ADDITIONS.items())
    return ('<label>Familia'+pick("design_family",DESIGN_FAMILIES,"CN")+'</label>'
        +'<label>Resistencia (PSI)<input name="design_psi" type="number" min="1" max="99999" step="1" value="'+psi+'" required></label>'
        +'<label>Edad'+pick("design_age",DESIGN_AGES,"28D")+'</label>'
        +'<label>Grava'+pick("design_stone",{"1":"Común 1 pulgada","2":"Fina ½ pulgada"},"1")+'</label>'
        +'<label><span data-consistency>Asentamiento (pulgadas)</span><input name="design_slump" type="number" min="0" max="12" step="0.25" value="'+slump+'" required></label>'
        +'<fieldset class="wide"><legend>Adiciones opcionales</legend>'+additions+'</fieldset>'
        +'<label class="wide">Código automático<input name="nombre_diseno" readonly></label>'
        +'<input type="hidden" name="resistencia_diseno">'
        +"""<script>(function(){const f=document.currentScript.closest('form');function refresh(){const e=f.elements;const p=e.design_psi.value;const expansion=['AN','AC','AF','AL','AA','TE','OE'].includes(e.design_family.value);const a=e.design_slump.value; e.design_slump.min=expansion?30:0;e.design_slump.max=expansion?80:12;e.design_slump.step=expansion?1:0.25;f.querySelector('[data-consistency]').textContent=expansion?'Expansión (cm)':'Asentamiento (pulgadas)'; e.nombre_diseno.value=[e.design_family.value,p,e.design_age.value,e.design_stone.value,a===''?'':String(Number(a)),...['MIC','MAC','PIG'].filter(k=>e['design_'+k].checked)].join('-');e.resistencia_diseno.value=p+' psi';}f.addEventListener('input',refresh);f.addEventListener('change',refresh);f.addEventListener('submit',refresh);refresh();})();</script>""")

def generated_design_code(form):
    def v(key): return form.get(key,[""])[0].strip()
    family,psi,age,stone,slump=(v("design_"+k) for k in ("family","psi","age","stone","slump"))
    if family not in DESIGN_FAMILIES or age not in DESIGN_AGES or stone not in ("1","2") or not fullmatch(r"[1-9][0-9]{0,4}",psi) or not fullmatch(r"[0-9]{1,2}(?:[.][0-9]{1,2})?",slump):
        raise ValueError("Completa los datos válidos de la nomenclatura.")
    n=float(slump)
    if family in DESIGN_EXPANSION:
        if not 30<=n<=80 or n!=int(n):
            raise ValueError("La expansión debe estar entre 30 y 80 cm enteros.")
    elif not 0<=n<=12 or n*4!=int(n*4):
        raise ValueError("El asentamiento debe estar entre 0 y 12 pulgadas, en cuartos de pulgada.")
    return "-".join([family,psi,age,stone,format(n,"g")]+[k for k in DESIGN_ADDITIONS if v("design_"+k)=="1"]),psi+" psi"


def concrete_admin_update(accounts, form):
    def value(key):
        return form.get(key, [""])[0].strip()

    action = value("accion")
    if action == "diseno":
        name, strength = generated_design_code(form)
        if not 1 <= len(name) <= 100 or len(strength) > 60:
            raise ValueError("Escribe un nombre de diseño y una resistencia válida si aplica.")
        doses = {}
        for key,label in DOSIS.items():
            amount = value(key).replace(",", ".")
            if amount:
                if not fullmatch(r"[0-9]{1,6}(?:[.][0-9]{1,4})?", amount):
                    raise ValueError(f"{label} requiere una cantidad no negativa con hasta cuatro decimales.")
                doses[key] = amount
        try:
            with connect(SAMPLES_DB) as db:
                db.execute("INSERT INTO concrete_designs(name, resistance, doses) VALUES (?, ?, ?)", (name, strength, json.dumps(doses)))
        except IntegrityError:
            raise ValueError("Ya existe un diseño con ese nombre.") from None
    elif action == "cargo":
        username, designation = value("usuario_cargo"), value("cargo_registro")
        if username not in accounts.usernames() or role_of(username) not in ("administrativo","concreto") or designation not in DESIGNATIONS:
            raise ValueError("Selecciona una cuenta y un cargo del listado.")
        with connect(SAMPLES_DB) as db:
            db.execute("INSERT OR REPLACE INTO concrete_assignments VALUES (?, ?)", (username, designation))
    else:
        raise ValueError("Acción inválida.")


def mix_names():
    with connect(SAMPLES_DB) as db:
        return [row[0] for row in db.execute("SELECT name FROM concrete_designs ORDER BY name COLLATE NOCASE")]


def select_options(name, options, selected="", blank="Seleccionar"):
    items = "".join(
        f'<option value="{escape(value, quote=True)}"{" selected" if value == selected else ""}>{escape(label)}</option>'
        for value, label in options
    )
    return f'<select name="{name}"><option value="">{escape(blank)}</option>{items}</select>'


CONCRETE_TYPES = {
    "plastico": ("Plástico", "slump"),
    "convencional": ("Convencional", "slump"),
    "outinord": ("Outinord", "slump"),
    "grouting": ("Grouting", "slump"),
    "pobre": ("Pobre o de limpieza", "slump"),
    "estructural": ("Estructural", "slump"),
    "no_estructural": ("No estructural", "slump"),
    "bombeable": ("Bombeable", "slump"),
    "vaciado_directo": ("De vaciado directo", "slump"),
    "fluido": ("Fluido medido por slump", "slump"),
    "alta_resistencia": ("De alta resistencia", "slump"),
    "alto_desempeno": ("De alto desempeño", "slump"),
    "resistencia_temprana": ("De resistencia temprana", "slump"),
    "bajo_calor": ("De bajo calor de hidratación", "slump"),
    "masivo": ("Masivo", "slump"),
    "pavimento": ("Para pavimento", "slump"),
    "prefabricado": ("Para prefabricados", "slump"),
    "fibras": ("Reforzado con fibras", "slump"),
    "aire_incorporado": ("Con aire incorporado", "slump"),
    "ligero": ("Liviano medido por slump", "slump"),
    "pesado": ("Pesado", "slump"),
    "agregado_reciclado": ("Con agregado reciclado", "slump"),
    "proyectado_humedo": ("Proyectado por vía húmeda", "slump"),
    "tremie_slump": ("Para colocación tremie medido por slump", "slump"),
    "decorativo": ("Decorativo o pigmentado", "slump"),
    "baja_permeabilidad": ("De baja permeabilidad", "slump"),
    "otro_slump": ("Otro concreto por slump", "slump"),
    "autonivelante": ("Autonivelante", "expansion"),
    "autocompactante": ("Autocompactante", "expansion"),
    "fibras_autocompactante": ("Autocompactante con fibras", "expansion"),
    "ligero_autocompactante": ("Autocompactante liviano", "expansion"),
    "alta_resistencia_autocompactante": ("Autocompactante de alta resistencia", "expansion"),
    "tremie_expansion": ("Para colocación tremie medido por expansión", "expansion"),
    "otro_expansion": ("Otro concreto por expansión", "expansion"),
}
MEASUREMENT_SETTINGS = {
    "slump": ("Asentamiento", "in", "1", tuple(str(Decimal(i) / 4) for i in range(49))),
    "expansion": ("Expansión", "cm", "5", tuple(str(i) for i in range(30, 81))),
}


def measured_value_text(value, unit):
    if unit == "cm":
        return f"{value} cm"
    amount = Decimal(value)
    whole = int(amount)
    rest = amount - whole
    fraction = {Decimal("0.25"): "¼", Decimal("0.5"): "½", Decimal("0.75"): "¾"}.get(rest)
    if fraction:
        value = f"{whole} {fraction}" if whole else fraction
    return f'{value}″'


def measured_label(reading, metadata):
    return measured_value_text(measurement_label(reading, metadata), measurement_settings(metadata)[1])


RESULT_COLORS = {"ok": "#08723d", "alert": "#bb1024", "pending": "#394354"}


def result_state(classification):
    return {"Dentro del intervalo": "ok", "Fuera del intervalo": "alert"}.get(classification, "pending")


def color_for_result(status):
    rgb = bytes.fromhex(RESULT_COLORS[result_state(status)][1:])
    return " ".join(f"{channel/255:.4f}" for channel in rgb)


def result_html(reading, metadata):
    state = result_state(concrete_comparison(reading, metadata))
    warning = '<span class="range-alert">Alerta · Fuera de tolerancia</span>' if state == "alert" else ""
    return f'<strong data-result="{state}">{measured_label(reading, metadata)}</strong>{warning}'


def measurement_option(value, unit):
    if unit == "cm":
        return f"{value} cm"
    amount = Decimal(value)
    whole = int(amount)
    fraction = {Decimal("0.25"): "1/4", Decimal("0.5"): "1/2", Decimal("0.75"): "3/4"}
    rest = amount - whole
    if not rest:
        return f'{whole}"'
    if rest not in fraction:
        return f"{value} in (valor anterior)"
    return f'{whole}" {fraction[rest]}' if whole else f'{fraction[rest]}"'


def measurement_choices(presets, value=""):
    if not value or value in presets or not fullmatch(r"[0-9]{1,5}(?:[.][0-9]{1,4})?", value):
        return presets
    return tuple(sorted((*presets, value), key=Decimal))


def measurement_method(metadata):
    return metadata.get("metodo_medicion", "slump")


def measurement_settings(metadata):
    return MEASUREMENT_SETTINGS[measurement_method(metadata)]


def measurement_value(reading, metadata):
    amount = Decimal(reading)
    if not metadata.get("unidad_asentamiento"):
        return amount / Decimal("2.54")
    return amount


def measurement_label(reading, metadata):
    value = measurement_value(reading, metadata)
    label = format(value, "f") if metadata.get("unidad_asentamiento") else f"{value:.2f}"
    return label.rstrip("0").rstrip(".") if "." in label else label


def sample_field_label(key, metadata):
    value = metadata[key]
    if key in ("objetivo", "tolerancia") and not metadata.get("unidad_asentamiento"):
        try:
            return measurement_label(value, metadata)
        except InvalidOperation:
            return f"{value} (dato histórico sin conversión)"
    return value


def record_designation(metadata, username):
    return metadata.get("cargo_registro") or assignment(username)


def norm_summary(metadata):
    norms = metadata.get("normas")
    if norms is None:
        return metadata.get("referencia", "")
    return " | ".join(f"{code} · {NORMS.get(code, 'Referencia histórica consignada.')}" for code in norms)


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


def element_identification(element, metadata):
    kind=metadata.get("tipo_elemento")
    codes=column_codes(metadata.get("columna",""))
    axes=[metadata[k].removeprefix("Eje ") for k in ("eje_alfabetico","eje_numerico") if metadata.get(k)]
    if kind=="viga" and metadata.get("ejes_viga"):
        axes=["-".join(beam_axes(metadata["ejes_viga"]))]
        codes=[]
    if codes:
        axes.append("-".join(codes))
    if kind in ("columna","columna_pantalla"):
        element="Columnas" if len(codes)>1 else "Columna"
    parts=[element]
    if axes:
        parts.append(("Eje " if len(axes)==1 and "-" not in axes[0] else "Ejes ") + " / ".join(axes))
    if kind=="columna_pantalla":
        parts.append("Pantalla")
    if kind in ("pantalla","columna_pantalla") and metadata.get("pantalla_codigo"):
        parts.append(metadata["pantalla_codigo"])
    if metadata.get("nivel_muestra"):
        parts.append("N"+metadata["nivel_muestra"])
    return " ".join(parts)


def element_silhouette(key):
    shape = CONCRETE_ELEMENTS[key][1]
    if key == "columna_pantalla":
        return (
            '<svg class="foundation" viewBox="0 0 72 66" fill="currentColor" role="img" '
            'aria-label="Columna unida a una pantalla de concreto">'
            f'<path d="{shape}"/>'
            '<path fill="#ffad56" d="M7 10L16 6L26 10L17 14ZM26 14L58 7L65 11L26 19Z"/>'
            '<path fill="#853605" d="M17 14L26 10V58L17 62Z"/></svg>'
        )
    if key == "cimentacion":
        return (
            '<svg class="foundation" viewBox="0 0 72 66" fill="currentColor" role="img" '
            'aria-label="Viga de cimentación unida a la columna y la zapata">'
            f'<path d="{shape}"/>'
            '<path fill="#853605" d="M2 52H47V62H2ZM27 4H32V42H27ZM32 32H69V36H32Z"/>'
            '<path fill="#ffa448" d="M9 42H40L47 52H2ZM32 24H69V27H32Z"/></svg>'
        )
    return f'<svg viewBox="0 0 72 66" fill="currentColor" aria-hidden="true"><path d="{shape}"/></svg>'


def concrete_element_picker(values):
    selected = values.get("tipo_elemento", [""])[0]
    cards = []
    for key, (label, _) in CONCRETE_ELEMENTS.items():
        checked = " checked" if key == selected else ""
        cards.append(
            f'<label class="element-card"><input type="radio" name="tipo_elemento" value="{key}" data-element-label="{escape(label, quote=True)}"{checked}>'
            f'{element_silhouette(key)}'
            f'<span>{label}</span></label>'
        )
    return '<fieldset class="wide element-picker"><legend>Tipo de elemento</legend><div class="element-grid">' + "".join(cards) + "</div></fieldset>"


ACCEPTANCE_TEXT = (
    "La consistencia del concreto está dentro del rango de tolerancia y cumple los criterios "
    "de aceptación evaluados según la especificación técnica registrada."
)


def concrete_comparison(reading, metadata):
    try:
        target = measurement_value(metadata.get("objetivo") or "", metadata)
        tolerance = measurement_value(metadata.get("tolerancia") or "", metadata)
    except InvalidOperation:
        return "Sin criterio comparable"
    if not target.is_finite() or not tolerance.is_finite() or target < 0 or tolerance < 0:
        return "Sin criterio comparable"
    return "Dentro del intervalo" if max(Decimal(0), target - tolerance) <= measurement_value(reading, metadata) <= target + tolerance else "Fuera del intervalo"


CONCEPT_OBSERVATIONS = {
    "uniforme": "Se observó un asentamiento uniforme.",
    "lateral": "Se observó desplazamiento lateral durante la prueba.",
    "colapso": "Se observó colapso de la muestra durante la prueba.",
    "segregacion": "Se observó separación visible de los componentes de la mezcla.",
    "exudacion": "Se registró agua libre en la superficie de la muestra.",
    "extension_regular": "La expansión observada fue uniforme alrededor del centro de la muestra.",
    "extension_irregular": "Se observó una expansión asimétrica de la muestra.",
    "mezcla_seca": "Durante la observación de campo se registró una consistencia visual rígida.",
    "mezcla_fluida": "Durante la observación de campo se registró una consistencia visual fluida.",
}
CONCEPT_ACTIONS = {
    "revisar": "Se recomienda revisar el resultado con el responsable de obra.",
    "repetir": "Se propone repetir el ensayo conforme al procedimiento aplicable.",
    "seguir": "Se propone dar seguimiento a la siguiente descarga.",
    "completar": "Se propone completar el objetivo o la tolerancia faltantes.",
    "documentar": "Se propone documentar la decisión de obra para este registro.",
}


# Field labels describe what the operator saw; the report renders the corresponding technical terminology.
FIELD_CONTROL = {
    "estado_descarga": ("¿En qué momento se tomó la lectura?", {
        "inicio": ("Al empezar la descarga", "La lectura se realizó al inicio de la descarga."),
        "durante": ("Mientras descargaban", "La lectura se realizó durante la descarga."),
        "final": ("Al terminar la descarga", "La lectura se realizó al final de la descarga."),
        "sin_dato": ("No se anotó", "El momento de la descarga no quedó documentado."),
    }),
    "aspecto_borde": ("¿Cómo se veía el borde o el contorno?", {
        "regular": ("Parejo", "El contorno de la muestra presentó una geometría regular."),
        "irregular": ("Disparejo", "El contorno de la muestra presentó irregularidades visibles."),
        "desprende": ("Se desprendieron partes", "Se observaron desprendimientos en el contorno de la muestra."),
        "sin_dato": ("No lo revisé", "La condición del contorno no fue evaluada."),
    }),
    "incidencia_ensayo": ("¿Pasó algo durante la prueba?", {
        "ninguna": ("Sin interrupciones", "Durante el ensayo no se consignaron interrupciones."),
        "espera": ("Hubo espera antes de medir", "Se registró un tiempo de espera previo a la lectura; su duración no se deduce del registro."),
        "interrupcion": ("Se interrumpió la prueba", "Se registró una interrupción durante la ejecución del ensayo."),
        "repeticion": ("Se hizo otra lectura", "El operador dejó constancia de una lectura repetida en campo."),
        "sin_dato": ("No se anotó", "Las incidencias del ensayo no quedaron documentadas."),
    }),
}


def field_control_phrases(metadata):
    return [
        choices[metadata[key]][1] for key, (_, choices) in FIELD_CONTROL.items()
        if metadata.get(key) in choices
    ]


def field_control_inputs(values):
    return "".join(
        f'<label>{prompt}{select_options(key, ((code, option[0]) for code, option in choices.items()), values.get(key, [""])[0], "Seleccionar si aplica")}</label>'
        for key, (prompt, choices) in FIELD_CONTROL.items()
    )


def technical_appearance(metadata):
    flow = {
        "Baja": "El operador clasificó la fluidez observada como baja.",
        "Media": "El operador clasificó la fluidez observada como media.",
        "Alta": "El operador clasificó la fluidez observada como alta.",
    }.get(metadata.get("fluidez_observada"), "")
    appearance = {
        "Homogéneo": "En la inspección visual se registró un aspecto homogéneo.",
        "Con segregación visible": "En la inspección visual se registró segregación visible de la mezcla.",
        "Con exudación visible": "En la inspección visual se registró exudación visible en la superficie.",
    }.get(metadata.get("aspecto_observado"), "")
    return " ".join(filter(None, (flow, appearance)))


def guided_concept(metadata, comparison):
    return " ".join(filter(None, (
        CONCEPT_OBSERVATIONS.get(metadata.get("concepto_observacion"), ""),
        metadata.get("concepto_nota", "").strip(),
        CONCEPT_ACTIONS.get(metadata.get("concepto_accion"), "") if comparison == "Fuera del intervalo" else "",
        ACCEPTANCE_TEXT if comparison == "Dentro del intervalo" else "",
    )))


OBSERVATION_LABELS = {
    "uniforme": "La mezcla bajó de forma pareja",
    "lateral": "La mezcla se desplazó hacia un lado",
    "colapso": "La muestra se derrumbó",
    "segregacion": "Se separó la piedra de la pasta",
    "exudacion": "Se vio agua en la superficie",
    "extension_regular": "La mezcla se abrió parejo hacia los lados",
    "extension_irregular": "La mezcla se abrió más hacia un lado",
    "mezcla_seca": "La mezcla se veía bastante firme",
    "mezcla_fluida": "La mezcla se veía muy suelta",
}
ACTION_LABELS = {
    "revisar": "Consultar al responsable de obra",
    "repetir": "Proponer repetir la prueba",
    "seguir": "Revisar la próxima descarga",
    "completar": "Confirmar el valor pedido o la tolerancia",
    "documentar": "Registrar la decisión de obra",
}
FIELD_CHOICES = {
    "vehiculo_descarga": DISCHARGE_VEHICLES,
    "punto_muestreo": ("Salida de planta", "Punto de descarga", "Antes de bombeo", "Después de bombeo", "Sitio de colocación", "Otro punto"),
    "clima": ("Soleado", "Parcialmente nublado", "Nublado", "Lluvia ligera", "Lluvia fuerte", "Otra condición"),
    "forma": ("Cónica", "Desplazamiento lateral", "Colapso", "Extensión uniforme", "Extensión irregular", "Sin verificar"),
}
FIELD_NOTES = {
    "normal": "Sin novedades observadas durante la prueba.",
    "interrumpida": "Se registró una interrupción durante la prueba.",
    "espera": "Se registró espera antes de iniciar la prueba.",
    "muestra_moldeada": "Las muestras moldeadas quedaron identificadas.",
    "requiere_revision": "Se reportó una novedad para revisión del responsable.",
}


def preserved_select(key, choices, value, blank="Seleccionar"):
    options = [(label, label) for label in choices]
    if value and value not in choices:
        options.append((value, value + " (registro anterior)"))
    return select_options(key, options, value, blank)


CORRECTION_ACTIONS = {
    "cargue": "Se verificó el registro de cargue en Dosimat.",
    "humedad_verificada": "Se verificó la humedad de arena y grava.",
    "humedad_corregida": "Se corrigió la dosificación por humedad de los agregados.",
    "aditivo": "Se verificó el registro de dosificación de aditivos.",
    "reensayo": "Se repitió el ensayo de consistencia.",
    "disposicion": "Se registró la disposición del bache.",
    "otra": "Se registró otra acción correctiva.",
}


def correction_fields(values):
    selected = values.get("correcciones_realizadas", [])
    options = "".join(
        f'<label><input type="checkbox" name="correcciones_realizadas" value="{key}"'
        f'{" checked" if key in selected else ""}> {escape(label)}</label>'
        for key, label in CORRECTION_ACTIONS.items()
    )
    evidence = escape(values.get("soporte_correccion", [""])[0])
    return f"""
<fieldset class="wide sample-form sample-group correction-fields" hidden disabled>
<legend>Correcciones realizadas</legend>
<input type="hidden" name="registro_correcciones" value="si">
<p class="wide">Marca las acciones ejecutadas y registra su soporte o resultado.</p>
{options}
<label class="wide">Soporte o resultado<textarea name="soporte_correccion" maxlength="1000"
placeholder="Ej. Registro de cargue, medición, hoja de corrección o resultado del reensayo">{evidence}</textarea></label>
<label>Bache <input name="asc19_lote" maxlength="160" value="{escape(values.get("asc19_lote",values.get("lote",[""]))[0],quote=True)}"></label>
<label>Obra ()<input name="asc19_obra" maxlength="160" value="{escape(values.get("asc19_obra",values.get("obra",[""]))[0],quote=True)}"></label>
<label>Volumen del bache (m³)<input name="asc19_volumen" inputmode="decimal" maxlength="14" value="{escape(values.get("asc19_volumen",values.get("volumen",[""]))[0],quote=True)}"></label>
<label>Resultado después del ajuste (misma unidad del ensayo)<input name="asc19_resultado_ajuste" inputmode="decimal" maxlength="14" value="{escape(values.get("asc19_resultado_ajuste",[""])[0],quote=True)}"></label>
</fieldset>
"""


def concept_builder(values):
    observation = select_options(
        "concepto_observacion", OBSERVATION_LABELS.items(),
        values.get("concepto_observacion", [""])[0], "Seleccionar observación",
    )
    action = select_options(
        "concepto_accion", ACTION_LABELS.items(),
        values.get("concepto_accion", [""])[0], "Seleccionar seguimiento",
    )
    return f"""
<fieldset class="wide sample-form sample-group concept-builder">
<legend>Observaciones del ensayo</legend>
{field_control_inputs(values)}
<label>¿Qué viste en la prueba?{observation}</label>
<label id="follow-up" hidden>¿Qué se debe hacer después?{action}</label>
<div class="wide concept-preview"><b>Borrador automático</b>
<p id="concepto-borrador" class="notes">Selecciona lo que observaste y el siguiente paso.</p></div>
</fieldset>
"""


def concrete_analysis(reading, metadata):
    measured = measurement_value(reading, metadata)
    metric, unit, _, _ = measurement_settings(metadata)
    measured_text = f"{measurement_label(reading, metadata)} {unit}"
    design = metadata.get("mezcla")
    context = f" para el diseño {design}" if design else ""
    reading_sentence = f"El control de consistencia del concreto fresco{context} registró un valor de {metric.lower()} de {measured_text}."
    result = concrete_comparison(reading, metadata)
    if result == "Sin criterio comparable":
        assessment = "La medición queda documentada para trazabilidad. La evaluación frente al diseño requiere un objetivo y una tolerancia comparables."
    else:
        target = measurement_value(metadata["objetivo"], metadata)
        tolerance = measurement_value(metadata["tolerancia"], metadata)
        lower, upper = max(Decimal(0), target - tolerance), target + tolerance
        deviation = measured - target
        movement = ("coincide con el valor especificado" if not deviation else
                    f"se sitúa {abs(deviation):.2f} {unit} {'por encima' if deviation > 0 else 'por debajo'} del valor especificado")
        assessment = (
            f"La lectura {movement} ({target:.2f} {unit}). "
            f"Frente al intervalo de control de {lower:.2f} a {upper:.2f} {unit}, "
            f"la lectura {'se encuentra dentro del criterio consignado' if result == 'Dentro del intervalo' else 'presenta una desviación respecto al criterio consignado'}."
        )
    shape = metadata.get("forma", "").strip()
    shape_note = f"Se registró una forma {shape.lower().rstrip('.')}." if shape else ""
    follow_up = (
        "Se recomienda remitir el resultado al responsable de obra para revisión."
        if result == "Fuera del intervalo" and not metadata.get("concepto_accion") else ""
    )
    result_detail = " ".join((reading_sentence, assessment))
    shape_key = {
        "Desplazamiento lateral": "lateral", "Colapso": "colapso",
        "Extensión uniforme": "extension_regular", "Extensión irregular": "extension_irregular",
    }.get(shape)
    if (shape_key and shape_key == metadata.get("concepto_observacion")) or shape == "Sin verificar":
        shape_note = ""
    observations = " ".join(filter(None, (
        *field_control_phrases(metadata), shape_note,
        CONCEPT_OBSERVATIONS.get(metadata.get("concepto_observacion"), ""),
    )))
    action = CONCEPT_ACTIONS.get(metadata.get("concepto_accion"), follow_up) if result == "Fuera del intervalo" else ""
    return "\n".join(filter(None, (
        result_detail,
        f"Observación de campo. {observations}" if observations else "",
        f"Seguimiento. {action}" if action else "",
        metadata.get("concepto_nota", "").strip(),
        metadata.get("dictamen", "").strip(),
        ACCEPTANCE_TEXT if result == "Dentro del intervalo" else "",
    )))


def report_fields(fields):
    return "<dl>" + "".join(
        f'<div><dt>{escape(label)}</dt><dd class="notes">{escape(value) if value else "Sin consignar"}</dd></div>'
        for label, value in fields
    ) + "</dl>"


def init_samples():
    with connect(SAMPLES_DB) as db:
        db.execute("""CREATE TABLE IF NOT EXISTS aggregate_moisture (
            day TEXT PRIMARY KEY,revision INTEGER NOT NULL, readings TEXT NOT NULL,
            author TEXT NOT NULL,stamp TEXT NOT NULL)""")
        db.execute("""
            CREATE TABLE IF NOT EXISTS samples (
                id INTEGER PRIMARY KEY,
                sample_date TEXT NOT NULL, sample_time TEXT NOT NULL,
                remision TEXT NOT NULL, elemento TEXT NOT NULL,
                slump TEXT NOT NULL, observaciones TEXT NOT NULL,
                photo TEXT NOT NULL, username TEXT NOT NULL
            )
        """)
        db.execute("""
            CREATE TABLE IF NOT EXISTS concrete_remission_sequences (
                year TEXT PRIMARY KEY,
                last_number INTEGER NOT NULL
            )
        """)
        db.execute("""CREATE TABLE IF NOT EXISTS concrete_remission_series (
            year TEXT NOT NULL,
            series TEXT NOT NULL CHECK(series IN ('REM','RAS')),
            last_number INTEGER NOT NULL,
            PRIMARY KEY (year, series)
        )""")
        db.execute("CREATE TABLE IF NOT EXISTS concrete_designs (name TEXT PRIMARY KEY COLLATE NOCASE, resistance TEXT NOT NULL DEFAULT '')")
        if "doses" not in {col[1] for col in db.execute("PRAGMA table_info(concrete_designs)")}:
            db.execute("ALTER TABLE concrete_designs ADD COLUMN doses TEXT NOT NULL DEFAULT '{}'")
        db.execute("""
            CREATE TABLE IF NOT EXISTS concrete_strength (
                id INTEGER PRIMARY KEY, design TEXT NOT NULL, specimen TEXT NOT NULL COLLATE NOCASE,
                remision TEXT NOT NULL, cast_day TEXT NOT NULL, readings TEXT NOT NULL,
                updated_by TEXT NOT NULL, revision INTEGER NOT NULL DEFAULT 0,
                UNIQUE (design, specimen, remision, cast_day)
            )
        """)
        columns = {column[1] for column in db.execute("PRAGMA table_info(concrete_strength)")}
        if "sample_details" not in columns:
            db.execute("ALTER TABLE concrete_strength ADD COLUMN sample_details TEXT NOT NULL DEFAULT '{}'")
        db.execute("CREATE TABLE IF NOT EXISTS concrete_assignments (username TEXT PRIMARY KEY, designation TEXT NOT NULL)")
        columns = {column[1] for column in db.execute("PRAGMA table_info(samples)")}
        if "deleted_at" not in columns:
            db.execute("ALTER TABLE samples ADD COLUMN deleted_at TEXT")
        if "revision" not in columns:
            db.execute("ALTER TABLE samples ADD COLUMN revision INTEGER NOT NULL DEFAULT 0")
        if "metadata" not in columns:
            db.execute("ALTER TABLE samples ADD COLUMN metadata TEXT NOT NULL DEFAULT '{}'")


        db.execute("CREATE INDEX IF NOT EXISTS sample_days ON samples(sample_date,deleted_at)")
        db.execute("CREATE INDEX IF NOT EXISTS samples_live_order ON samples(sample_date,sample_time,id) WHERE deleted_at IS NULL")
        if not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='daily_reports'").fetchone():
            db.execute("BEGIN IMMEDIATE")
            db.execute("""CREATE TABLE IF NOT EXISTS daily_reports (
                day TEXT PRIMARY KEY, revision TEXT, issued TEXT, pdf BLOB)""")
            db.execute("""INSERT OR IGNORE INTO daily_reports(day)
                SELECT DISTINCT sample_date FROM samples WHERE deleted_at IS NULL""")


def can_build_concrete_report(username):
    return bool(username) and (username == ADMIN_USERNAME or (role_of(username) == "concreto" and assignment(username) == "Jefe de planta"))


def load_concrete_edit(identifier):
    with connect(SAMPLES_DB) as db:
        row = db.execute("""
            SELECT sample_date, sample_time, remision, elemento, slump, observaciones, photo, metadata, revision
            FROM samples WHERE id = ? AND deleted_at IS NULL
        """, (identifier,)).fetchone()
    if row is None:
        return None
    day, hour, remision, element, reading, notes, photo, raw, revision = row
    metadata = json.loads(raw)
    kind = metadata.get("tipo_elemento", "")
    prefix = CONCRETE_ELEMENTS.get(kind, ("", ""))[0]
    detail = element
    if prefix and kind != "otro":
        if element == prefix:
            detail = ""
        elif element.startswith(prefix + " · "):
            detail = element[len(prefix) + 3:]
    values = {key: [value] for key, value in metadata.items() if isinstance(value, str)}
    for key in ("objetivo", "tolerancia"):
        if metadata.get(key):
            converted = sample_field_label(key, metadata)
            values[key] = [converted if fullmatch(r"[0-9]{1,5}(?:[.][0-9]{1,4})?", converted) else ""]
    values.update({
        "fecha": [day], "hora": [hour], "remisión": [remision], "elemento": [detail],
        "asentamiento": [measurement_label(reading, metadata)], "observaciones": [notes], "foto": [photo],
        "hacer_muestra": ["si" if concrete_record_type(metadata) == "Asentamiento y muestra" else "no"],
        "hacer_otros_ensayos": ["si" if additional_test_results(metadata) or metadata.get("foto_aire") or metadata.get("foto_temperatura") else "no"],
        "normas": [code for code in metadata.get("normas", []) if code in NORMS],
        "revision": [str(revision)],
    })
    values["correcciones_realizadas"] = metadata.get("correcciones_realizadas", [])
    # Don't send megabytes of existing pictures inside the HTML form.
    for key in PHOTO_LIMITS:
        source = values.get(key, [""])[0]
        values[key] = [edit_evidence_path(identifier, key, source) if valid_photo_data(source) else ""]
    return values


FLUIDITY_OPTIONS = ("Baja", "Media", "Alta", "No evaluada")
ASPECT_OPTIONS = ("Homogéneo", "Con segregación visible", "Con exudación visible", "No evaluado")


TAPE_MARKS = {
    "50": "5 cm", "100": "10 cm", "150": "15 cm", "200": "20 cm", "250": "25 cm",
    "50.8": "2 pulgadas", "101.6": "4 pulgadas", "152.4": "6 pulgadas", "203.2": "8 pulgadas",
}


def photo_reading(mark, reference, scale_mm):
    if scale_mm not in TAPE_MARKS or not fullmatch(r"[0-9]{1,5},[0-9]{1,5}", reference):
        raise ValueError("Selecciona y marca una graduación visible del flexómetro.")
    x, tick = map(int, reference.split(","))
    _, zero, _, rod = map(int, mark.split(","))
    if max(x, tick) > 10000 or zero - tick < 500:
        raise ValueError("Elige una graduación más alejada del cero o toma la foto más cerca.")
    # Both distances use the same vertical scale. Round to the nearest quarter inch.
    numerator = (zero - rod) * int(Decimal(scale_mm) * 10) * 4
    denominator = (zero - tick) * 254
    if numerator > 48 * denominator:
        raise ValueError("La estimación supera 12 pulgadas. Revisa la escala y los puntos.")
    return Decimal((2 * numerator + denominator) // (2 * denominator)) / 4


def checked_photo(data):
    if data and (not data.startswith(PHOTO_PREFIX) or pdf_jpeg(data) is None):
        raise ValueError("Selecciona una fotografía JPEG válida.")
    return data


def checked_evidence_photo(key, data, previous=""):
    if not data or data == previous:
        return checked_photo(data)
    image = pdf_jpeg(data) if data.startswith(PHOTO_PREFIX) else None
    if image is None:
        raise ValueError("Selecciona una fotografía JPEG válida.")
    if len(image[0]) > PHOTO_LIMITS[key]:
        raise ValueError("Vuelve a seleccionar la fotografía para comprimirla antes de guardar.")
    return data


def next_concrete_remission(db, year, record_type):
    """Independent annual series; called within the caller's write transaction."""
    series = "REM" if record_type == "muestra" else "RAS"
    prefix = f"{series}-{year}-"
    counter = db.execute(
        "SELECT last_number FROM concrete_remission_series WHERE year=? AND series=?", (year,series)
    ).fetchone()
    if counter is None:
        # Include deleted records and previously issued sample identifiers.
        existing = db.execute("""SELECT remision FROM samples WHERE remision LIKE ?
            UNION ALL SELECT json_extract(metadata,'$.codigo_muestra') FROM samples
            WHERE json_extract(metadata,'$.codigo_muestra') LIKE ?""", (prefix+"%",prefix+"%"))
        previous = max((int(value[len(prefix):]) for (value,) in existing
                        if value and fullmatch(prefix + r"[0-9]{4,12}", value)), default=0)
        number = previous + 1
        db.execute("INSERT INTO concrete_remission_series(year,series,last_number) VALUES (?,?,?)", (year,series,number))
    else:
        number = counter[0] + 1
        db.execute("UPDATE concrete_remission_series SET last_number=? WHERE year=? AND series=?", (number,year,series))
    return f"{prefix}{number:04d}"


def admin_sample_timestamp(day, hour):
    """Normalize browser time inputs (HH:MM or HH:MM:SS) in Colombian local time."""
    if not fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", day) or not fullmatch(r"[0-9]{2}:[0-9]{2}(?::[0-9]{2})?", hour):
        raise ValueError("El administrador debe ingresar una fecha y hora válidas.")
    try:
        return date.fromisoformat(day).isoformat(), time.fromisoformat(hour).strftime("%H:%M:%S")
    except ValueError:
        raise ValueError("El administrador debe ingresar una fecha y hora válidas.") from None


def save_sample(form, user, identifier=None):
    def field(name, limit, required=True):
        value = form.get(name, [""])[0].strip()
        if len(value) > limit or (required and not value):
            raise ValueError("Revisa el campo " + name + ".")
        return value

    prior = {}
    prior_element = ""
    prior_reading = ""
    prior_notes = ""
    prior_photo = ""
    if identifier is not None:
        revision = field("revision", 12)
        if not revision.isascii() or not revision.isdecimal():
            raise ValueError("Versión de registro inválida.")
        with connect(SAMPLES_DB) as db:
            row = db.execute("SELECT metadata, revision, elemento, slump, observaciones, photo, sample_date, sample_time FROM samples WHERE id = ? AND deleted_at IS NULL", (identifier,)).fetchone()
        if row is None or row[1] != int(revision):
            raise ValueError("El registro cambió o fue eliminado. Regresa al historial y ábrelo de nuevo.")
        prior = json.loads(row[0])
        prior_element = row[2]
        prior_reading = measurement_label(row[3], prior)
        prior_notes = row[4]
        prior_photo = row[5]
        day, hour = row[6:8]
    else:
        day, hour = local_timestamp().split()
    # Accept references only for an unchanged photo of this exact record and field.
    # An empty value is still an explicit removal; a data URI is a new upload.
    for key in PHOTO_LIMITS:
        requested = form.get(key, [""])[0]
        if requested.startswith("/concreto/editar-foto/"):
            stored = prior_photo if key == "foto" else prior.get(key, "")
            if identifier is None or not stored or not compare_digest(requested.encode(), edit_evidence_path(identifier, key, stored).encode()):
                raise ValueError("La fotografía guardada cambió o no corresponde al registro. Vuelve a abrirlo.")
            form[key] = [stored]
    if user == ADMIN_USERNAME:
        day, hour = admin_sample_timestamp(field("fecha", 10), field("hora", 8))
    form["fecha"], form["hora"] = [day], [hour]
    type_key = field("tipo_concreto", 24, False)
    if type_key and type_key not in CONCRETE_TYPES:
        raise ValueError("Selecciona un tipo de concreto válido.")
    method = CONCRETE_TYPES[type_key][1] if type_key else measurement_method(prior)
    metric, unit, default_tolerance, presets = MEASUREMENT_SETTINGS[method]
    diameters = {}
    if method == "expansion":
        for key in ("diametro_1", "diametro_2"):
            value = field(key, 6, False).replace(",", ".")
            if value:
                if not fullmatch(r"[0-9]{1,3}(?:[.][0-9]{1,2})?", value) or Decimal(value) <= 0:
                    raise ValueError("Ingresa diámetros positivos en cm, con hasta dos decimales.")
                diameters[key] = value
    if len(diameters) == 1:
        raise ValueError("Completa ambos diámetros para calcular la extensión.")
    if diameters:
        raw_reading = format(sum(map(Decimal, diameters.values())) / 2, "f")
    else:
        raw_reading = field("asentamiento", 8).replace(",", ".")
    if not fullmatch(r"[0-9]{1,4}(?:[.][0-9]{1,4})?", raw_reading):
        raise ValueError(f"Ingresa un valor numérico en {unit} para {metric.lower()}.")
    reading = Decimal(raw_reading)
    if not reading.is_finite() or reading < 0:
        raise ValueError(f"Ingresa un valor en {unit} mayor o igual a cero.")
    if type_key and not diameters and reading not in tuple(map(Decimal, presets)):
        unchanged = identifier is not None and method == measurement_method(prior) and reading == Decimal(prior_reading)
        if not unchanged:
            raise ValueError(f"Selecciona el valor medido de {metric.lower()} en la lista.")
    element_type = field("tipo_elemento", 20, False)
    if element_type and element_type not in CONCRETE_ELEMENTS:
        raise ValueError("Selecciona un tipo de elemento válido.")
    detail = field("elemento", 120, False)
    if element_type and element_type != "otro":
        elemento = prior_element if prior.get("tipo_elemento") == element_type else CONCRETE_ELEMENTS[element_type][0]
    elif detail:
        elemento = detail
    else:
        raise ValueError("Selecciona un tipo de elemento o escribe cuál se fundió.")
    choice = field("hacer_muestra", 2, False)
    if choice not in ("", "si", "no"):
        raise ValueError("Selecciona si se tomó una muestra de concreto.")
    metadata = {
        key: field(key, 1000 if key in LONG_SAMPLE_FIELDS else 160, False)
        for _, group in SAMPLE_GROUPS for key, _ in group
    } if choice == "si" else {}
    if choice == "si":
        for key in (*[k for _,group in SAMPLE_GROUPS for k,_ in group], "mixer_muestra","cementante_muestra"):
            if key not in form and key in prior:
                metadata[key]=prior[key]
        metadata.update({k:v for k,v in prior.items() if k.startswith("asc_")})
        metadata["cliente_muestra"]=field("cliente_muestra",160,False)
        for key in (*SAMPLE_NUMBERS,*WITNESSES):
            if key in WITNESSES and not needs_witnesses(metadata):
                if prior.get(key):
                    metadata[key]=prior[key]
                continue
            raw=field(key,14,False).replace(",",".")
            if raw and (not fullmatch(r"[0-9]{1,9}(?:[.][0-9]{1,4})?",raw) or Decimal(raw)<=0):
                raise ValueError("Revisa el registro de muestras. Usa valores positivos con hasta cuatro decimales y deja vacíos los fallos pendientes.")
            metadata[key]=raw
    if choice == "si":
        metadata["hora_muestreo"] = hour if user == ADMIN_USERNAME else (prior.get("hora_muestreo") or hour)
    metadata.update({key: field(key, 160, False) for key in COMMON_SAMPLE if key not in ("columna","ejes_viga")})
    metadata["columna"] = ", ".join(column_codes(form.get("columna", [""])[0],strict=True))
    for key, options in (
        ("eje_alfabetico", AXES_ALPHA),
        ("eje_numerico", AXES_NUMBER),
        ("mezcla", (*mix_names(), prior.get("mezcla", ""))),
    ):
        if metadata[key] and metadata[key] not in options and metadata[key] != prior.get(key):
            raise ValueError("Selecciona una opción válida para " + key.replace("_", " ") + ".")
    if type_key:
        target = metadata["objetivo"]
        previous = sample_field_label("objetivo", prior) if prior.get("objetivo") else ""
        preserved_target = identifier is not None and method == measurement_method(prior) and target == previous
        if target and target not in presets and not preserved_target:
            raise ValueError("Selecciona un valor especificado de la lista del método elegido.")
        metadata["tolerancia"] = default_tolerance
    else:
        # Older forms and historical records still accept their saved numeric criteria.
        for key in ("objetivo", "tolerancia"):
            if metadata[key]:
                raw = metadata[key].replace(",", ".")
                if not fullmatch(r"[0-9]{1,5}(?:[.][0-9]{1,4})?", raw):
                    raise ValueError(f"Ingresa un valor válido en {unit} para {key}.")
                metadata[key] = raw
    metadata["tipo_concreto"] = type_key
    metadata["metodo_medicion"] = method
    if method == "expansion":
        metadata.update(diameters)
        metadata["foto_extension"] = checked_evidence_photo(
            "foto_extension", field("foto_extension", 1_200_000, False), prior.get("foto_extension", "")
        )
    norms = [METHOD_NORMS[method]]
    if choice == "si":
        norms.append(SPECIMEN_NORM)
    metadata["tipo_elemento"] = element_type
    if element_type=="viga":
        beam=beam_axes(form.get("ejes_viga",[""])[0])
        if beam:
            metadata["ejes_viga"]=", ".join(beam)
            metadata["columna"]=metadata["eje_numerico"]=metadata["eje_alfabetico"]=""
    if element_type in ("pantalla","columna_pantalla"):
        wall=field("pantalla_codigo",8,False).upper()
        if wall and not fullmatch("W[0-9]{1,6}",wall):
            raise ValueError("Revisa el código de pantalla. Ejemplo: W04.")
        metadata["pantalla_codigo"]=wall
    level=field("nivel_muestra",14,False).upper().removeprefix("N").strip().replace(",",".")
    if level:
        if not fullmatch(r"[+-]?[0-9]{1,5}(?:[.][0-9]{1,3})?",level):
            raise ValueError("Revisa el nivel. Ejemplos: +0,50 o -1,25.")
        number=Decimal(level) or Decimal(0)
        metadata["nivel_muestra"]=format(number,"+.3f" if number*100!=int(number*100) else "+.2f")
    metadata["nombre_muestra"]=element_identification(elemento,metadata)
    metadata["resistencia"] = (
        prior.get("resistencia", "") if identifier is not None and metadata["mezcla"] == prior.get("mezcla", "")
        else mix_resistance(metadata["mezcla"])
    )
    metadata["unidad_asentamiento"] = unit
    outside = concrete_comparison(reading, metadata) == "Fuera del intervalo"
    for key, options in (("concepto_observacion", CONCEPT_OBSERVATIONS), ("concepto_accion", CONCEPT_ACTIONS)):
        if key == "concepto_accion" and not outside:
            metadata[key] = prior.get(key, "")
            continue
        selected = field(key, 30, False) if key in form else prior.get(key, "")
        if selected and selected not in options:
            raise ValueError("Selecciona una opción válida para construir el concepto técnico.")
        metadata[key] = selected
    metadata["concepto_nota"] = prior.get("concepto_nota", "")
    metadata["dictamen"] = prior.get("dictamen", "")
    metadata["acciones"] = prior.get("acciones", "")
    norms.extend(code for code in prior.get("normas", []) if code not in NORMS)
    for key in ("referencia", "frente"):
        if key in prior:
            metadata[key] = prior[key]
    metadata.update(cargo_registro=prior.get("cargo_registro") or assignment(user), normas=norms)
    metadata["tipo_registro"] = "muestra" if choice == "si" else "asentamiento"
    visual = field("asc19_visual",20,False) if "asc19_visual" in form else prior.get("asc19_visual","")
    if visual not in ("","conforme","no_conforme"):
        raise ValueError("Selecciona un resultado válido de la inspección visual.")
    metadata["asc19_visual"] = visual
    metadata["asc19_reviewer"] = user if can_build_concrete_report(user) and form.get("asc19_review")==["si"] else ""



    extra = field("hacer_otros_ensayos", 2, False)
    if extra not in ("", "si", "no"):
        raise ValueError("Indica si se realizaron otros ensayos.")
    selected_tests=set()
    if extra == "si":
        tests = {
            key: field(key, 2000 if key == "otros_resultados" else 12, False)
            for key, _ in OTHER_TEST_FIELDS
        }
        if "ensayos_guiados" in form:
            selected_tests=set(form.get("ensayo_activo",[]))
            if not selected_tests or not selected_tests.issubset(tests):
                raise ValueError("Selecciona al menos un ensayo adicional.")
            for key in tests:
                if key not in selected_tests:
                    tests[key]=""
                elif not tests[key] and not form.get(TEST_PHOTOS.get(key,""),[""])[0]:
                    raise ValueError("Falta el resultado de " + dict(OTHER_TEST_FIELDS)[key] + ".")
        else:
            selected_tests={key for key,v in tests.items() if v or form.get(TEST_PHOTOS.get(key,""),[""])[0]}
        if not any(tests.values()) and not any(form.get(key, [""])[0] for key in ("foto_aire", "foto_temperatura")):
            raise ValueError("Registra al menos un resultado en otros ensayos.")
        for key, label in OTHER_TEST_FIELDS[:3]:
            if tests[key]:
                raw = tests[key].replace(",", ".")
                if not fullmatch(r"[+-]?[0-9]+(?:[.][0-9]+)?", raw):
                    raise ValueError(f"Ingresa un valor numérico en {label}.")
                value = Decimal(raw)
                if key == "contenido_aire" and not 0 <= value <= 100:
                    raise ValueError("Ingresa el contenido de aire como un porcentaje entre 0 y 100.")
                tests[key] = format(value, "f")
        metadata.update(tests)
    for key, options in (("fluidez_observada", FLUIDITY_OPTIONS), ("aspecto_observado", ASPECT_OPTIONS)):
        choice = field(key, 50, False)
        if choice and choice not in options:
            raise ValueError("Selecciona una opción válida de fluidez o aspecto.")
        metadata[key] = choice
    for test,key in TEST_PHOTOS.items():
        metadata[key] = (checked_evidence_photo(key, field(key, 1_200_000, False), prior.get(key, ""))
                         if test in selected_tests else "")
    metadata["normas"]=list(dict.fromkeys([*norms,*(code for key,code in TEST_NORMS.items() if key in selected_tests)]))
    for key, (_, choices) in FIELD_CONTROL.items():
        selected = field(key, 30, False) if key in form else prior.get(key, "")
        if selected and selected not in choices:
            raise ValueError("Selecciona las condiciones de campo del listado.")
        metadata[key] = selected
    note_code = field("novedad_campo", 30, False)
    if note_code and note_code not in FIELD_NOTES:
        raise ValueError("Selecciona una novedad del listado.")
    metadata["novedad_campo"] = note_code
    notes = FIELD_NOTES.get(note_code, field("observaciones", 2000, False))
    if identifier is not None and not note_code and not prior.get("novedad_campo"):
        notes = prior_notes
    actions = prior.get("correcciones_realizadas", [])
    support = prior.get("soporte_correccion", "")
    author = prior.get("correcciones_usuario", "")
    recorded_at = prior.get("correcciones_fecha", "")
    if outside and form.get("registro_correcciones") == ["si"]:
        actions = list(dict.fromkeys(form.get("correcciones_realizadas", [])))
        support = field("soporte_correccion", 1000, False)
        if any(action not in CORRECTION_ACTIONS for action in actions):
            raise ValueError("Selecciona las correcciones ejecutadas de la lista.")
        if bool(actions) != bool(support):
            raise ValueError("Selecciona las correcciones realizadas y consigna su soporte o resultado.")
        if (actions, support) != (prior.get("correcciones_realizadas", []), prior.get("soporte_correccion", "")):
            author, recorded_at = (user, local_timestamp()) if actions else ("", "")
    metadata.update(correcciones_realizadas=actions, soporte_correccion=support,
                    correcciones_usuario=author, correcciones_fecha=recorded_at)
    for key in ("asc19_lote","asc19_obra","asc19_volumen","asc19_resultado_ajuste"):
        metadata[key] = prior.get(key,"")
        if outside and "registro_correcciones" in form and key in form:
            value = field(key,160 if key in ("asc19_lote","asc19_obra") else 14,False)
            if key in ("asc19_volumen","asc19_resultado_ajuste") and value:
                value=value.replace(",",".")
                if not fullmatch(r"[0-9]{1,5}(?:[.][0-9]{1,4})?",value):
                    raise ValueError("Revisa las cantidades del registro de ajuste.")
            metadata[key]=value
    if metadata.get("asc19_resultado_ajuste") and not actions:
        raise ValueError("Registra las acciones ejecutadas para consignar el resultado posterior al ajuste.")
    photo = checked_evidence_photo("foto", field("foto", 1_200_000, False), prior_photo)
    if method == "expansion":
        for i,src in enumerate((photo, metadata["foto_extension"]),1):
            line = field(f"linea{i}",24,False)
            tick = field(f"tick{i}",11,False)
            scale = field(f"regla{i}",3,False)
            if not src or not line:
                continue
            if not diameters or not fullmatch(r"(?:[0-9]{1,5},){3}[0-9]{1,5}",line):
                raise ValueError("Completa ambos diámetros y revisa las marcas.")
            coords = list(map(int,line.split(",")))
            x,y,a,b = coords
            if max(coords)>10000 or max(abs(a-x),abs(b-y))<100:
                raise ValueError("Marca los dos extremos de la torta.")
            metadata[f"linea{i}"] = line
            metadata[f"regla{i}"] = scale
            if scale:
                if scale not in {str(n) for n in range(10,101,10)} or not fullmatch(r"[0-9]{1,5},[0-9]{1,5}",tick):
                    raise ValueError(f"Marca la graduación del diámetro {i}.")
                u,v = map(int,tick.split(","))
                span,ref = (a-x,u-x) if abs(a-x)>=abs(b-y) else (b-y,v-y)
                if max(u,v)>10000 or abs(ref)<500 or span*ref<=0 or abs((a-x)*(v-y)-(b-y)*(u-x))>500*abs(span):
                    raise ValueError("Revisa la alineación del flexómetro y sus marcas.")
                expected = (2*abs(span)*int(scale)*10+abs(ref))//(2*abs(ref))
                if Decimal(diameters[f"diametro_{i}"])*10 != expected or field(f"ver_d{i}",3,False)!="si":
                    raise ValueError(f"Confirma el diámetro {i} con la lectura en campo.")
                metadata[f"tick{i}"] = tick
                metadata[f"ver_d{i}"] = "si"
    if photo and method == "slump":
        mark = field("marca_foto", 24, False)
        if "marca_foto" not in form and prior_photo == photo:
            mark = prior.get("marca_foto", "")
        if mark and mark != "clear":
            if not fullmatch(r"[0-9]{1,5}(,[0-9]{1,5}){3}", mark):
                raise ValueError("Marca los dos puntos de la medición en la foto.")
            x1, y1, x2, y2 = map(int, mark.split(","))
            if max(x1, y1, x2, y2) > 10000 or y1 < y2:
                raise ValueError("Marca primero el concreto y luego el borde inferior de la varilla.")
            metadata["marca_foto"] = mark
        reference = field("marca_escala", 11, False)
        if reference:
            if not metadata.get("marca_foto"):
                raise ValueError("Completa los puntos de la medición en la foto.")
            scale_mm = field("escala_mm", 5)
            estimate = photo_reading(mark, reference, scale_mm)
            if reading != estimate or field("lectura_verificada", 2, False) != "si":
                raise ValueError("Confirma la lectura con la medida de campo o selecciona la medida manual.")
            metadata.update(marca_escala=reference, escala_mm=scale_mm, lectura_verificada="si")
    def assign_sample_code(db, remission):
        if metadata["tipo_registro"] != "muestra" or metadata.get("codigo_muestra"):
            return
        if fullmatch(r"REM-[0-9]{4}-[0-9]{4,12}", remission):
            metadata["codigo_muestra"] = remission
        elif fullmatch(r"RE-[0-9]{4}-[0-9]{5,12}", remission):
            metadata["codigo_muestra"] = "M-" + remission[3:]
        elif fullmatch(r"RAS-[0-9]{4}-[0-9]{4,12}", remission):
            # If a sample was added to an already issued slump record, preserve
            # the original remission and assign a separate new sample code.
            metadata["codigo_muestra"] = next_concrete_remission(db, day[:4], "muestra")

    if identifier is not None:
        with connect(SAMPLES_DB) as db:
            db.execute("BEGIN IMMEDIATE")
            row = db.execute("SELECT remision FROM samples WHERE id=?", (identifier,)).fetchone()
            if row:
                assign_sample_code(db, row[0] or "")
            changed = db.execute("""
                UPDATE samples SET sample_date=?, sample_time=?, elemento=?, slump=?,
                    observaciones=?, photo=?, metadata=?, revision=revision+1 WHERE id=? AND revision=? AND deleted_at IS NULL
            """, (day, hour, elemento, format(reading, "f"), notes, photo,
                  json.dumps(metadata, ensure_ascii=False), identifier, int(revision))).rowcount
        if not changed:
            raise ValueError("El registro cambió o fue eliminado. Regresa al historial y ábrelo de nuevo.")
        return identifier
    with connect(SAMPLES_DB) as db:
        db.execute("BEGIN IMMEDIATE")
        remision = next_concrete_remission(db, day[:4], metadata["tipo_registro"])
        assign_sample_code(db, remision)
        result = db.execute("""
            INSERT INTO samples
            (sample_date, sample_time, remision, elemento, slump, observaciones, photo, username, metadata)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
        """, (day, hour, remision, elemento, format(reading, "f"), notes, photo, user,
              json.dumps(metadata, ensure_ascii=False)))
        return result.lastrowid


def diameter_label(metadata, i):
    val = metadata.get(f"diametro_{i}")
    return f"{val} cm" if val else ""


def diameter_editor(i, values):
    def val(key, default=""):
        return escape(values.get(key+str(i), [default])[0], quote=True)
    options = select_options(f"regla{i}", [(str(n),f"{n} cm") for n in range(10,101,10)],val("regla","30"),"Ingresar diámetro manualmente")
    return f"""
    <fieldset class="wide" id="diam-editor{i}" hidden disabled style="text-align:center">
    <legend>Medir diámetro {i}</legend><label>Graduación visible del flexómetro{options}</label>
    <input type="hidden" name="linea{i}" value="{val('linea')}">
    <input type="hidden" name="tick{i}" value="{val('tick')}">
    <p role="status"></p>{marked_photo("")}
    <div><button type="button">Volver a marcar</button></div>
    <label><input type="checkbox" name="ver_d{i}" value="si" style="width:auto" {"checked" if val("ver_d")=="si" else ""}> Confirmo el diámetro {i} con la lectura en campo</label>
    </fieldset>"""


def marked_photo(source, mark="", label="", state="pending"):
    # Coordinates are relative to the original frame, in ten-thousandths.
    x1, y1, x2, y2 = [int(n) / 100 for n in (mark or "0,0,0,0").split(",")]
    side = "left" if x1+x2 > 100 else ""
    return f"""
<span class="measure-photo"><img decoding="async" alt="Foto de asentamiento" {f'src="{escape(source, quote=True)}"' if source else ''}>
<svg aria-hidden="true" style="display:{'block' if mark else 'none'}">
<line x1="{x1}%" y1="{y1}%" x2="{x2}%" y2="{y2}%" stroke="white" stroke-width="5"/>
<line x1="{x1}%" y1="{y1}%" x2="{x2}%" y2="{y2}%" stroke="#252525" stroke-width="2"/>
<circle cx="{x1}%" cy="{y1}%" r="4" stroke="white" stroke-width="2" fill="#252525"/>
<circle cx="{x2}%" cy="{y2}%" r="4" stroke="white" stroke-width="2" fill="#252525"/>
</svg><b class="{side}" data-result="{state}" style="left:{(x1+x2)/2}%;top:{(y1+y2)/2}%" {'' if mark else 'hidden'}>{escape(label)}</b></span>"""


def photo_control(key, title, value="", identifier=None):
    ref = fullmatch(EDIT_PHOTO_ROUTE, value)
    is_reference = bool(ref and identifier is not None and int(ref[1]) == identifier and ref[2] == key)
    if not is_reference and not valid_photo_data(value):
        value = ""
    encoded = escape(value, quote=True)
    # JS sets newly uploaded/retained data URIs from the hidden field once.
    image_attrs = f'src="{encoded}"' if is_reference else "" if value else "hidden"
    safe_title = escape(title)
    return f"""
<fieldset class="photo-card wide" data-photo data-photo-limit="{(120 if key in ("foto","foto_extension") else 80)*1024}" data-photo-side="{1440 if key in ("foto","foto_extension") else 1120}">
<legend id="foto-titulo-{key}">{safe_title}</legend>
<label class="photo-zone">
<span class="photo-placeholder" data-photo-placeholder {'hidden' if value else ''}>
<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6" aria-hidden="true"><path d="M7 6l1.5-2h7L17 6h3a2 2 0 0 1 2 2v11H2V8a2 2 0 0 1 2-2z"/><circle cx="12" cy="12" r="3.5"/></svg>
<strong>Seleccionar o tomar fotografía</strong>
<small>Toca el recuadro para elegir una foto o usa el botón de cámara.</small>
</span>
<img class="evidence" loading="lazy" decoding="async" alt="Vista previa de la evidencia" {image_attrs}>
<input id="foto-galeria-{key}" type="file" accept="image/*" aria-labelledby="foto-titulo-{key} foto-seleccionar-{key}">
</label>
<div class="photo-actions">
<label id="foto-seleccionar-{key}" for="foto-galeria-{key}">Seleccionar foto</label>
<label class="photo-camera">Tomar foto<input type="file" accept="image/*" capture="environment" aria-label="Tomar fotografía" aria-describedby="foto-titulo-{key}"></label>
<button type="button" class="photo-remove" data-remove {'hidden' if not value else ''}>Quitar foto</button>
</div>
<input type="hidden" name="{key}" value="{encoded}">
<button type="button" data-download-photo hidden>Guardar foto en el celular</button>
<small data-download-info hidden>Busca el JPG en Descargas. Si cambias los datos, vuelve a descargar la foto actualizada.</small>
<p class="photo-status" role="status">{"Fotografía adjunta." if value else "Aún no hay foto adjunta."}</p>
</fieldset>
"""



DIAMETER_SCRIPT = """  const diameterViews=diameterInputs.map((input,index)=>{
    const i=index+1, box=document.getElementById('diam-editor'+i);
    const src=form.elements[index?'foto_extension':'foto'], parent=src.closest('[data-photo]');
    const line=form.elements['linea'+i], tick=form.elements['tick'+i], scale=form.elements['regla'+i], check=form.elements['ver_d'+i];
    const surface=box.querySelector('.measure-photo'), img=surface.querySelector('img'), svg=surface.querySelector('svg'), badge=surface.querySelector('b');
    const tip=box.querySelector('p'), dot=document.createElement('span');
    dot.style.cssText='position:absolute;background:#f70;border:2px solid white;border-radius:50%;width:14px;height:14px;transform:translate(-50%,-50%);pointer-events:none';
    surface.append(dot);
    img.alt='Extensión · Diámetro '+i;
    surface.style.touchAction='none';
    surface.style.cursor='crosshair';
    img.draggable=false;
    let p=line.value?line.value.split(',').map(Number):[];
    if(tick.value && p.length===4)p.push(...tick.value.split(',').map(Number));
    const pct=n=>n/100+'%';
    function change(){
      check.checked=false;
      if(scale.value){
        input.value='';
        if(p.length===6){
          const [x,y,a,b,u,v]=p, dx=a-x,dy=b-y;
          const [span,ref]=Math.abs(dx)>=Math.abs(dy)?[dx,u-x]:[dy,v-y];
          if(Math.abs(ref)>=500 && span*ref>0 && Math.abs(dx*(v-y)-dy*(u-x))<=500*Math.abs(span)){
            const n=Math.floor((2*Math.abs(span)*Number(scale.value)*10+Math.abs(ref))/(2*Math.abs(ref)));
            if(n>0 && n<10000)input.value=String(n/10);
          }
        }
      }
      updateAverage();updateConcept();
    }
    surface.onpointerdown=e=>{
      if(!e.isPrimary)return;
      e.preventDefault();
      const rect=img.getBoundingClientRect(), norm=v=>Math.round(Math.max(0,Math.min(1,v))*10000);
      const x=norm((e.clientX-rect.left)/rect.width),y=norm((e.clientY-rect.top)/rect.height);
      if(p.length===(scale.value?6:4))p=[];
      if(p.length===2 && Math.max(Math.abs(x-p[0]),Math.abs(y-p[1]))<100)return;
      p.push(x,y);change();
    };
    scale.onchange=()=>{p=p.slice(0,4);change()};
    input.addEventListener('input',()=>{if(p.length){scale.value='';p=p.slice(0,4);check.checked=false;}});
    box.querySelector('button').onclick=()=>{p=[];change()};
    parent.addEventListener('photochange',()=>{if(p.length)input.value='';p=[];check.checked=false;updateAverage();updateConcept()});
    return state=>{
      const enabled=activeMethod==='expansion' && !!src.value;
      box.disabled=box.hidden=!enabled;
      if(index || activeMethod==='expansion')parent.querySelector('.photo-zone').hidden=enabled;
      if(!enabled)return;
      if(img.getAttribute('src')!==src.value)img.src=src.value;
      const [x,y,a,b,u,v]=p, full=p.length>=4;
      line.value=full?p.slice(0,4).join(','):'';
      tick.value=p.length===6?p.slice(4).join(','):'';
      check.required=!!(p.length && scale.value);
      check.disabled=check.parentElement.hidden=!check.required;
      check.setCustomValidity(check.required && (!tick.value || !input.value)?'Completa las marcas del diámetro '+i:'');
      tip.textContent=!p.length?'Toca el borde de la torta donde está el cero del flexómetro.':!full?'Toca el borde opuesto sobre el mismo diámetro.':scale.value && !tick.value?'Toca la marca de '+scale.value+' cm desde el cero.':input.value?'Diámetro '+i+' · '+input.value+' cm':scale.value?'Revisa la alineación y vuelve a marcar.':'Ingresa el diámetro en cm arriba.';
      dot.hidden=!p.length || p.length===4;
      if(!dot.hidden){dot.style.left=pct(u??x);dot.style.top=pct(v??y)}
      svg.style.display=full?'block':'none';badge.hidden=!full || !input.value;
      if(!full)return;
      svg.querySelectorAll('line').forEach(l=>[x,y,a,b].forEach((n,j)=>l.setAttribute(['x1','y1','x2','y2'][j],pct(n))));
      svg.querySelectorAll('circle').forEach((c,j)=>{c.setAttribute('cx',pct(p[2*j]));c.setAttribute('cy',pct(p[2*j+1]))});
      badge.textContent=input.value+' cm';badge.dataset.result=state;
      badge.style.left=pct((x+a)/2);badge.style.top=pct((y+b)/2);badge.classList.toggle('left',x+a>10000);
    };
  });
"""

MARK_SCRIPT = """
  const editor = document.getElementById('mark-editor');
  const surface = editor.querySelector('.measure-photo');
  const photo = form.elements.foto;
  const card = photo.closest('[data-photo]');
  const field = form.elements.marca_foto;
  const picture = surface.querySelector('img');
  const overlay = surface.querySelector('svg');
  const badge = surface.querySelector('b');
  const help = document.getElementById('mark-help');
  const dots = overlay.querySelectorAll('circle');
  let points = /^([0-9]{1,5},){3}[0-9]{1,5}$/.test(field.value) ? field.value.split(',').map(Number) : [];
  const scaleControl = form.elements.escala_mm;
  const scaleField = form.elements.marca_escala;
  const verify = form.elements.lectura_verificada;
  const estimate = document.getElementById('estimate');
  const scaleDot = document.createElement('span');
  scaleDot.className = 'scale-point';
  surface.append(scaleDot);
  if (points.length === 4 && /^[0-9]{1,5},[0-9]{1,5}$/.test(scaleField.value)) {
    points.push(...scaleField.value.split(',').map(Number));
  }
  let dragging = null;
  function refreshEstimate() {
    verify.checked = false;
    if (activeMethod === 'slump' && photo.value && scaleControl.value && points.length === 6) {
      const numerator = (points[1]-points[3]) * Math.round(Number(scaleControl.value)*10) * 4;
      const denominator = (points[1]-points[5]) * 254;
      const inches = Math.round(numerator/denominator)/4;
      readingSelect.value = numerator > 48 * denominator ? '' : String(inches);
    } else if (scaleField.value && activeMethod === 'slump') {
      readingSelect.value = '';
    }
    updateConcept();
  }
  function showMark(state) {
    const enabled = activeMethod === 'slump' && !!photo.value;
    editor.hidden = !enabled;
    card.querySelector('.photo-zone').hidden = enabled;
    const calibrated = enabled && !!scaleControl.value && points.length === 6;
    scaleField.value = calibrated ? points.slice(4).join(',') : '';
    verify.required = calibrated && !!readingSelect.value;
    verify.disabled = verify.parentElement.hidden = !verify.required;
    scaleDot.hidden = !calibrated;
    if (!enabled) return;
    if (picture.getAttribute('src') !== photo.value) picture.src = photo.value;
    const complete = points.length >= 4;
    field.value = complete ? points.slice(0,4).join(',') : 'clear';
    document.getElementById('photo-advice').hidden = !scaleControl.value;
    estimate.textContent = '';
    if (calibrated) {
      estimate.textContent = readingSelect.value ? 'Estimación · ' + readingSelect.selectedOptions[0].textContent :
        'La estimación supera 12 pulgadas. Revisa los puntos y la escala.';
    }
    estimate.dataset.result = state;
    if (calibrated) {
      scaleDot.style.left = (points[4]/100) + '%';
      scaleDot.style.top = (points[5]/100) + '%';
    }
    overlay.style.display = points.length ? 'block' : 'none';
    const [x, y, endX = x, endY = y] = points;
    if (!points.length) help.textContent = scaleControl.value ?
      '1. Toca el cero del flexómetro donde apoya sobre el concreto.' : '1. Toca el punto de medición sobre el concreto.';
    else if (!complete) help.textContent = '2. Toca la parte inferior de la varilla sobre ese punto.';
    else if (scaleControl.value && !calibrated) help.textContent = '3. Toca la marca de ' + scaleControl.selectedOptions[0].textContent + ' en el flexómetro.';
    else help.textContent = 'Arrastra los puntos para ajustar la medición.';
    badge.hidden = !complete || !form.elements.asentamiento.value;
    badge.dataset.result = state;
    if (!points.length) return;
    const pct = n => (n / 100) + '%';
    for (const line of overlay.querySelectorAll('line')) {
      line.setAttribute('x1', pct(x));
      line.setAttribute('y1', pct(y));
      line.setAttribute('x2', pct(endX));
      line.setAttribute('y2', pct(endY));
    }
    dots[0].setAttribute('cx', pct(x));
    dots[0].setAttribute('cy', pct(y));
    dots[1].setAttribute('cx', pct(endX));
    dots[1].setAttribute('cy', pct(endY));
    badge.style.left = pct((x + endX)/2);
    badge.style.top = pct((y + endY)/2);
    badge.classList.toggle('left', x + endX > 10000);
    badge.textContent = form.elements.asentamiento.selectedOptions[0]?.textContent || '';
  }
  function resetMark() {
    points = [];
    dragging = null;
    field.value = 'clear';
    refreshEstimate();
  }
  scaleControl.addEventListener('change', () => {
    points = points.slice(0,4);
    refreshEstimate();
  });
  readingSelect.addEventListener('change', () => {
    if (activeMethod !== 'slump') return;
    points = points.slice(0,4);
    scaleControl.value = '';
    verify.checked = false;
  });
  card.addEventListener('photochange', () => {
    if (photo.value && !scaleControl.value) scaleControl.value = '100';
    resetMark();
  });
  document.getElementById('reset-mark').onclick = resetMark;
  function position(event) {
    const rect = picture.getBoundingClientRect();
    const clamp = v => Math.round(10000 * Math.min(1, Math.max(0, v)));
    return [clamp((event.clientX-rect.left)/rect.width), clamp((event.clientY-rect.top)/rect.height)];
  }
  function movePoint(event) {
    if (!dragging || dragging.id !== event.pointerId) return;
    const [x,y] = position(event);
    const index = dragging.index;
    if ((index === 2 && y > points[1]) || (index === 0 && y < points[3])) {
      help.textContent = 'La varilla debe quedar arriba del concreto. Ajusta el punto.';
      return;
    }
    const tick = index === 4 ? y : points[5];
    if (tick !== undefined && (index === 0 ? y : points[1]) - tick < 500) {
      help.textContent = 'Toca una graduación por encima del cero, con suficiente separación.';
      return;
    }
    points[index] = x;
    points[index+1] = y;
    refreshEstimate();
  }
  surface.onpointerdown = event => {
    if (dragging || !picture.naturalWidth) return;
    event.preventDefault();
    let index = points.length;
    if (index === 6 || (index === 4 && !scaleControl.value)) {
      const [x,y] = position(event);
      const distance = i => Math.hypot((points[i]-x)*picture.width, (points[i+1]-y)*picture.height);
      index = distance(0) < distance(2) ? 0 : 2;
      if (points.length === 6 && distance(4) < distance(index)) index = 4;
    }
    dragging = {index, id:event.pointerId};
    surface.setPointerCapture(event.pointerId);
    movePoint(event);
  };
  surface.onpointermove = movePoint;
  surface.onlostpointercapture = event => {
    if (dragging?.id === event.pointerId) dragging = null;
  };
"""


COMPACT_SCRIPT = """
  // Decode each original once; keep a clean, bounded-size canvas for future stamps.
  async function prepareEvidence(file, maxSide=1800) {
    let source, objectUrl;
    try {
      if (typeof createImageBitmap === 'function') {
        try { source = await createImageBitmap(file); } catch {}
      }
      if (!source) {
        objectUrl = URL.createObjectURL(file);
        source = new Image();
        source.src = objectUrl;
        if (source.decode) await source.decode();
        else await new Promise((resolve,reject)=>{source.onload=resolve;source.onerror=reject;});
      }
      const width=source.naturalWidth||source.width, height=source.naturalHeight||source.height;
      if (!width||!height) throw Error('Imagen sin dimensiones');
      const scale=Math.min(1,maxSide/Math.max(width,height));
      const canvas=document.createElement('canvas');
      canvas.width=Math.max(1,Math.round(width*scale));
      canvas.height=Math.max(1,Math.round(height*scale));
      const ctx=canvas.getContext('2d',{alpha:false});
      ctx.fillStyle='#fff';ctx.fillRect(0,0,canvas.width,canvas.height);
      ctx.imageSmoothingQuality='high';ctx.drawImage(source,0,0,canvas.width,canvas.height);
      return canvas;
    } finally {
      if (objectUrl) URL.revokeObjectURL(objectUrl);
      if (source && typeof source.close==='function') source.close();
    }
  }
  async function compactEvidence(file, limit, stamp=null, prepared=null) {
    const clean=prepared ? await prepared : await prepareEvidence(file,1800);
    const width=clean.width,height=clean.height;
    const logo=stamp ? await stampLogo() : null;
    const canvas=document.createElement('canvas'), ctx=canvas.getContext('2d',{alpha:false});
    let side=Math.max(width,height), quality=stamp ? .78 : .84;
    for(let attempt=0;attempt<7;attempt++){
      const scale=Math.min(1,side/Math.max(width,height));
      canvas.width=Math.max(1,Math.round(width*scale));
      canvas.height=Math.max(1,Math.round(height*scale));
      ctx.imageSmoothingQuality='high';
      ctx.drawImage(clean,0,0,canvas.width,canvas.height);
      if(stamp)drawEvidenceStamp(ctx,canvas.width,canvas.height,stamp,logo);
      const blob=await new Promise(resolve=>canvas.toBlob(resolve,'image/jpeg',quality));
      if(!blob || blob.type!=='image/jpeg')throw Error('No se pudo convertir la foto');
      if(blob.size<=limit){
        const data=await new Promise((resolve,reject)=>{
          const reader=new FileReader();
          reader.onload=()=>resolve(reader.result);reader.onerror=reject;reader.readAsDataURL(blob);
        });
        canvas.width=canvas.height=1;
        return {data,bytes:blob.size};
      }
      // Estimate the new resolution directly, rather than repeatedly encoding
      // almost the same high-resolution image.
      const ratio=Math.sqrt(limit/blob.size);
      side=Math.max(Math.min(540,Math.max(width,height)),Math.floor(side*Math.max(.65,Math.min(.94,ratio*1.06))));
      quality=Math.max(.48,quality-.06);
    }
    canvas.width=canvas.height=1;
    throw Error('No se pudo alcanzar el límite JPEG');
  }
"""
PHOTO_SCRIPT = """
<script>
(() => {
""" + COMPACT_SCRIPT + """
  async function stampLogo(){
    const logo=document.getElementById("concrete-photo-logo");
    if(!logo.complete || !logo.naturalWidth) await logo.decode();
    return logo;
  }
  function drawEvidenceStamp(ctx,w,h,data,logo){
    ctx.save();
    const width=w*.20;
    const logoHeight=width*logo.naturalHeight/logo.naturalWidth;
    ctx.fillStyle='#fff';
    ctx.fillRect(w-width,0,width,logoHeight);
    ctx.drawImage(logo,w-width,0,width,logoHeight);
    const size=Math.min(w*.031,h*.036);
    const margin=w*.007;
    ctx.font='bold '+size+'px Arial, sans-serif';
    ctx.textAlign='right';
    const rows=[];
    for(const [index,part] of data.entries()){
    if(!part)continue;
    if(index===1){rows.push(part);continue;}
    let text='';
    for(const word of part.split(' ')){
      if(text && ctx.measureText(text+' '+word).width>w-2*margin){
        rows.push(text);text='';
      }
      text+=(text?' ':'')+word;
    }
    rows.push(text);
    }
    const step=Math.min(size*1.16,h*.34/rows.length);
    const gradient=ctx.createLinearGradient(0,h-step*(rows.length+1.4),0,h);
    gradient.addColorStop(0,'rgba(0,0,0,0)');
    gradient.addColorStop(1,'rgba(0,0,0,.58)');
    ctx.fillStyle=gradient;
    ctx.fillRect(0,h-step*(rows.length+1.4),w,step*(rows.length+1.4));
    ctx.shadowColor='rgba(0,0,0,.95)';
    ctx.shadowBlur=size*.11;ctx.shadowOffsetY=size*.045;
    ctx.fillStyle='white';
    rows.forEach((line,i)=>{
      ctx.font='bold '+(step/1.16)+'px Arial, sans-serif';
      if(i===1 && data[1]){
        const fit=Math.min(1,(w-2*margin)/ctx.measureText(line).width);
        ctx.font='bold '+(fit*step/1.16)+'px Arial, sans-serif';
      }
      ctx.fillText(line,w-margin,h-step*(rows.length-i-.75),w-2*margin);
    });
    ctx.restore();
  }
  let counter=0;
  function nextPhoto(){
    counter++;
    try{
      counter=Math.max(counter,(Number(localStorage.getItem('obra.indiceFoto'))||0)+1);
      localStorage.setItem('obra.indiceFoto',String(counter));
    }catch{}
    return counter;
  }
  const geoStatus=document.getElementById('geo-status');
  const retryGeo=document.getElementById('geo-retry');
  const comuna=document.getElementById('photo-comuna');
  const district=document.getElementById('photo-district');
  function propertyLine(road,number=''){
    const [street,plateText]=road.split('#');
    const streetName=street.trim();
    const plate=String(number||plateText||'').replace(/^\\s*#\\s*/,'').trim().replace(/\\s*-\\s*/g,'-').toUpperCase();
    if(!plate)return streetName;
    return streetName+' #'+plate.replace(/SUR$/i,'Sur');
  }
  function placeLines(features){
    const nearby=features.map(f=>f.properties||{});
    const roadOf=p=>p.street||(p.osm_key==='highway'?p.name:'');
    const nearest=nearby.find(roadOf)||nearby[0];
    if(!nearest)throw Error();
    const road=roadOf(nearest);
    const same=nearby.filter(p=>roadOf(p)===road && (!p.city||!nearest.city||p.city===nearest.city));
    const first=k=>same.find(p=>p[k])?.[k]||'';
    const town=nearest.city||first('city')||nearest.municipality||nearest.town||nearest.village||(['city','town','village','municipality'].includes(nearest.osm_value)?nearest.name:'')||nearest.locality||'';
    const zone=nearest.neighbourhood||nearest.neighborhood||nearest.district||nearest.suburb||
      first('district')||first('suburb')||nearby.find(p=>['neighbourhood','suburb','quarter'].includes(p.osm_value)&&(!p.city||!town||p.city===town))?.name||'';
    const area=[zone,nearest.district,nearest.suburb].find(x=>x&&/comuna *[0-9]+/i.test(x));
    const parts=[road?propertyLine(road,nearest.housenumber):'',zone===town?'':(area&&area!==zone&&!/comuna/i.test(zone)?zone+', '+area:zone),town,nearest.state||first('state')];
    if(!parts.some(Boolean))throw Error();
    return parts;
  }
  function stampTime(moment){
    const t=new Date(moment.getTime()-5*3600000);
    const month='Enero Febrero Marzo Abril Mayo Junio Julio Agosto Septiembre Octubre Noviembre Diciembre'.split(' ')[t.getUTCMonth()];
    const h=t.getUTCHours(),pad=n=>String(n).padStart(2,'0');
    return 'Fecha: '+t.getUTCDate()+' de '+month+' de '+t.getUTCFullYear()+'   Hora: '+pad(h%12||12)+
      t.toISOString().slice(13,19)+(h<12?' a.m':' p.m');
  }
  function serverPhotoMoment(form){
    return new Date(Number(form.dataset.serverEpoch)+performance.now()-Number(form.dataset.serverPerf));
  }
  function selectedPhotoMoment(form, captured){
    if(form.dataset.timestampEditable!=='1')return captured;
    const f=form.elements;
    if(!f.fecha.value || !f.hora.value || !f.fecha.validity.valid || !f.hora.validity.valid)return captured;
    const chosen=new Date(f.fecha.value+'T'+f.hora.value+'-05:00');
    return Number.isFinite(chosen.getTime())?chosen:captured;
  }
  function zoneLabel(zone,manual,number){
    const match=zone.match(/comuna *([0-9]+)/i);
    const name=(manual||zone.replace(/comuna *[0-9]+/i,'')).replace(/^[ ,:–-]+|[ ,:–-]+$/g,'').replace(/^barrio +/i,'');
    const code=number||match?.[1];
    return [name?'Barrio '+name:'',code?'Comuna '+code:''].filter(Boolean).join(', ');
  }
  const gpsLimit=5;
  let locating=0;
  function distanceMeters(lat,lon,geometry){
    if(geometry?.type!=='Point'||!Array.isArray(geometry.coordinates))return Infinity;
    const [x,y]=geometry.coordinates;
    if(!Number.isFinite(x)||!Number.isFinite(y)||Math.abs(x)>180||Math.abs(y)>90)return Infinity;
    const rad=Math.PI/180;
    const a=Math.sin((y-lat)*rad/2)**2+Math.cos(lat*rad)*Math.cos(y*rad)*Math.sin((x-lon)*rad/2)**2;
    return 12742000*Math.asin(Math.min(1,Math.sqrt(a)));
  }
  async function streetAddress(lat,lon,accuracy){
    const controller=new AbortController();
    const cancel=setTimeout(()=>controller.abort(),6500);
    try{
      const params=new URLSearchParams({lat:lat.toFixed(7),lon:lon.toFixed(7),limit:'30',radius:'1'});
      const response=await fetch('https://photon.komoot.io/reverse?'+params,{
        signal:controller.signal,credentials:'omit',referrerPolicy:'no-referrer',cache:'no-store'});
      if(!response.ok)throw Error();
      const {features}=await response.json();
      const candidates=features.map(f=>({f,d:distanceMeters(lat,lon,f?.geometry)}))
        .filter(p=>p.d<=1000).sort((a,b)=>a.d-b.d);
      const result=['','','',''];
      for(const {f,d} of candidates){
        let parts;
        try{parts=placeLines([f])}catch{continue}

        if(result[2]&&parts[2]&&result[2]!==parts[2])continue;
        if(result[3]&&parts[3]&&result[3]!==parts[3])continue;
        if(accuracy<=gpsLimit && d<=gpsLimit && !result[0])result[0]=parts[0];
        if(accuracy<=gpsLimit && d<=gpsLimit && !result[1])result[1]=parts[1];
        if(!result[2])result[2]=parts[2];
        if(!result[3])result[3]=parts[3];
      }
      if(!result.some(Boolean))throw Error('sin-punto');
      return result;
    }finally{clearTimeout(cancel)}
  }
  function bestFix(){
    return new Promise((resolve,reject)=>{
      const geo=navigator.geolocation;
      let best=null,id,settle,done=false;
      const finish=err=>{
        if(done)return;
        done=true;
        clearTimeout(timer);
        clearTimeout(settle);
        if(id!==undefined)geo.clearWatch(id);
        if(err?.code===1)return reject(err);
        if(best)resolve(best);
        else reject({precision:best?.accuracy});
      };
      const timer=setTimeout(()=>finish(),25000);
      const read=({coords})=>{
        if(done||![coords.latitude,coords.longitude,coords.accuracy].every(Number.isFinite))return;
        if(coords.accuracy<=0||Math.abs(coords.latitude)>90||Math.abs(coords.longitude)>180)return;
        if(!best||coords.accuracy<best.accuracy)best=coords;
        if(best.accuracy<=2)finish();
        else if(best.accuracy<=gpsLimit){if(!settle)settle=setTimeout(()=>finish(),2500);}
        else geoStatus.textContent='Afinando ubicación GPS · ±'+Math.ceil(best.accuracy)+' m…';
      };
      try{
        const options={enableHighAccuracy:true,timeout:24500,maximumAge:0};
        if(geo.watchPosition)id=geo.watchPosition(read,e=>{if(e.code===1)finish(e)},options);
        else geo.getCurrentPosition(p=>{read(p);finish()},finish,options);
      }catch(e){finish(e)}
    });
  }
  function locate(){
    locating++;
    retryGeo.disabled=true;
    geoStatus.textContent='Obteniendo ubicación del dispositivo…';
    return (async()=>{
      try{
        const {latitude,longitude,accuracy}=await bestFix();

        const pair=latitude.toFixed(6)+', '+longitude.toFixed(6);
        const precision='±'+Math.ceil(accuracy)+' m';
        geoStatus.textContent=pair+' · '+precision+' · Consultando dirección…';
        let value=['','','',''];
        if(accuracy<=1000){
          try{value=await streetAddress(latitude,longitude,accuracy)}catch{}
        }
        value.pair=pair;
        value.precision=precision;
        value.approximate=accuracy>gpsLimit;
        geoStatus.textContent=[pair,precision,value[2],value[3]].filter(Boolean).join(' · ')+(value.approximate?' · El margen de error supera 5 m. Reintenta a cielo abierto.':'')+
          (value[0]?' · '+value[0]:' · Sin dirección verificada. Coordenadas disponibles solo para consulta.');
        if(!value[2]||!value[3])geoStatus.textContent+=" · Pulsa Actualizar ubicación para buscar ciudad y departamento.";
        return value;
      }catch(e){
        geoStatus.textContent=e?.code===1?'Permite la ubicación precisa en el navegador y pulsa Actualizar ubicación.':
          'Sin lectura GPS. Activa la ubicación precisa y pulsa Actualizar ubicación desde el lugar de la toma.';
        district.closest('details').open=true;
        return '';
      }
    })().finally(()=>{retryGeo.disabled=--locating>0});

  }
  // One GPS lookup per group of nearby captures; it does not block compression.
  let sharedLocation=null;
  function photoLocation(){
    if(sharedLocation)return sharedLocation;
    sharedLocation=locate().finally(()=>{sharedLocation=null;});
    return sharedLocation;
  }
  const pendingLocations=new Set();
  retryGeo.addEventListener('click',async()=>{
    const value=await photoLocation();
    if(value)for(const apply of pendingLocations)apply(value);
  });
  const submit = document.getElementById('guardar');
  const pending = new Set();
  for (const card of document.querySelectorAll('[data-photo]')) {
    const inputs = card.querySelectorAll('input[type=file]');
    const encoded = card.querySelector('input[type=hidden]');
    const preview = card.querySelector('img');
    const placeholder = card.querySelector('[data-photo-placeholder]');
    const status = card.querySelector('.photo-status');
    const remove = card.querySelector('[data-remove]');
    const download=card.querySelector('[data-download-photo]');
    const info=card.querySelector('[data-download-info]');
    let photoDate='', automatic=false;
    download.hidden=info.hidden=!encoded.value;
    if(encoded.value && !preview.getAttribute('src'))preview.src=encoded.value;
    function saveLocal(){
      if(!encoded.value.startsWith('data:image/jpeg;base64,') && !encoded.value.startsWith('/concreto/editar-foto/'))return;
      const link=document.createElement('a');
      const kind=card.querySelector('legend').textContent.trim().normalize('NFD')
        .replace(/[\u0300-\u036f]/g,'').replace(/[^a-zA-Z0-9]+/g,'-');
      link.href=encoded.value;
      link.download=['Altos-de-ValleVerde',kind,photoDate || form.elements.fecha.value,index || 'registro'].join('-')+'.jpg';
      link.target='_blank';
      link.rel='noopener';
      document.body.appendChild(link);
      try{ link.click(); }finally{ link.remove(); }
    }
    download.addEventListener('click',saveLocal);
    let version = 0, original=null, prepared=null, captured=null, index=0, previous='', timer;
    const form=submit.form;
    let position='',geoTask=null,fromGallery=false;
    const correction=document.createElement('label');
    correction.hidden=true;
    correction.textContent='Dirección de esta foto (opcional)';
    const manualStreet=document.createElement('input');
    manualStreet.maxLength=90;
    manualStreet.autocomplete='off';
    manualStreet.placeholder='Escribe la dirección si falta o es incorrecta';
    correction.append(manualStreet);
    const maps=document.createElement('a');
    maps.target='_blank';
    maps.rel='noopener noreferrer';
    maps.hidden=true;
    status.after(maps,correction);
    manualStreet.addEventListener('input',refresh);
    manualStreet.addEventListener('keydown',e=>{if(e.key==='Enter')e.preventDefault()});
    function details(moment=selectedPhotoMoment(form,captured)){
      const f=form.elements;
      const type=f.tipo_concreto.selectedOptions[0]?.textContent || 'Concreto';
      const site=(!f.obra?.matches(':disabled') && f.obra?.value.trim()) || form.dataset.site;
      const title=card.querySelector('legend').textContent.trim().replace(/^Foto de /i,'');
      const [street,zone,town,department]=position||['','','',''];
      return [stampTime(moment),[manualStreet.value.trim()||street,zoneLabel(zone,district.value.trim(),comuna.value.trim())].filter(Boolean).join(', '),
              type.trim()+'- '+title,
              document.getElementById('identificacion-elemento').value.trim(),
              'Cliente: Planeacion y edificacion SAS',
              'Obra: '+site.replace(/^Altos de ValleVerde$/i,'Altos de Valleverde'),
              [town,department].filter(Boolean).join(" - ")];
    }
    function refresh(){
      if(!original || form.inert || JSON.stringify(details())===previous)return;
      clearTimeout(timer);
      download.disabled=true;
      pending.add(card);submit.disabled=true;
      timer=setTimeout(()=>render(original,false),300);
    }
    pendingLocations.add(value=>{
      if(!original||form.inert||geoTask||!value.some(Boolean)||(position?.[0]&&!value[0]))return;
      if(position?.[2]&&position?.[3]&&(!value[2]||!value[3])&&!value[0])return;
      if(!confirm('Nueva lectura '+value.pair+' ('+value.precision+'). ¿Estás en el mismo lugar? Aplicar la ubicación actual a '+card.querySelector('legend').textContent+' y descargar la foto corregida.'))return;
      position=value;
      if(JSON.stringify(details())!==previous){automatic=true;refresh()}
    });
    form.addEventListener('identificationchange',refresh);
    if(form.dataset.timestampEditable==='1'){
      for(const field of [form.elements.fecha,form.elements.hora]){
        field.addEventListener('input',refresh);
        field.addEventListener('change',refresh);
      }
    }
    for(const field of [district,comuna])field.addEventListener('input',refresh);
    remove.addEventListener('click', () => {
      automatic=false;download.hidden=info.hidden=true;
      correction.hidden=true;manualStreet.value="";
      maps.hidden=true;maps.removeAttribute("href");
      version++;clearTimeout(timer);original=null;prepared=null;geoTask=null;previous='';
      pending.delete(card);
      submit.disabled = pending.size > 0;
      encoded.value = '';
      card.dispatchEvent(new Event('photochange'));
      preview.removeAttribute('src');
      preview.hidden = remove.hidden = true;
      placeholder.hidden = false;
      for (const input of inputs) input.value = '';
      status.textContent = 'Aún no hay foto adjunta.';
    });
    for (const input of inputs) input.addEventListener('change', async () => {
      const file = input.files[0];
      if (!file) return;
      clearTimeout(timer);
      manualStreet.value="";correction.hidden=true;
      maps.hidden=true;maps.removeAttribute("href");
      original=file;
      previous='';
      fromGallery=!input.hasAttribute('capture');
      position='';
      // Start decoding immediately, in parallel with the device's optional GPS fix.
      prepared=prepareEvidence(file,Number(card.dataset.photoSide)||1440);
      const locationTask=photoLocation();
      geoTask=locationTask;
      locationTask.then(value=>{
        if(original!==file || geoTask!==locationTask)return;
        geoTask=null;
        if(form.inert)return;
        if(!value){
          if(previous && encoded.value)status.textContent=status.textContent.replace('GPS en segundo plano; ya puedes continuar','GPS no disponible; puedes continuar');
          return;
        }
        position=value;
        if(previous && JSON.stringify(details())!==previous)refresh();
      }).catch(()=>{if(geoTask===locationTask)geoTask=null;});
      automatic=true;download.disabled=true;
      index=nextPhoto();
      captured=serverPhotoMoment(form);
      input.value='';
      render(file,true);
    });
    async function render(file, fresh){
      clearTimeout(timer);
      const attempt = ++version;
      pending.add(card);
      submit.disabled = true;
      status.textContent = 'Preparando fotografía…';
      try {
        // Give a fast GPS response a short opportunity to arrive while decoding;
        // if it is slow, complete the photo first and refresh its stamp later.
        const shortWait=fresh && geoTask ? Promise.race([geoTask,new Promise(resolve=>setTimeout(resolve,850))]) : Promise.resolve();
        const [clean]=await Promise.all([prepared,shortWait]);
        if(attempt!==version || form.inert)return;
        status.textContent='Comprimiendo fotografía…';
        const moment=selectedPhotoMoment(form,captured);
        const lines=details(moment);
        const { data, bytes } = await compactEvidence(file, Number(card.dataset.photoLimit), lines, clean);
        if (attempt !== version) return;
        photoDate=new Date(moment.getTime()-5*3600000).toISOString().slice(0,19).replace(/:/g,'-');
        encoded.value = data;
        previous=JSON.stringify(lines);
        card.dispatchEvent(new Event(fresh?'photochange':'stampchange'));
        preview.src = data;
        preview.hidden = remove.hidden = false;
        placeholder.hidden = true;
        correction.hidden=false;
        manualStreet.placeholder=position?.[0]||'Escribe la dirección si la conoces';
        maps.hidden=!position?.pair;
        if(position?.pair){
          maps.href='https://www.google.com/maps/search/?api=1&query='+encodeURIComponent(position.pair.replace(' ',''));
          maps.textContent='Abrir en Google Maps · '+position.pair;
        }
        const source=(position?.pair?'GPS '+position.precision+(position.approximate?' · Sin dirección exacta':''):geoTask?'GPS en segundo plano; ya puedes continuar':'Sin coordenadas · Pulsa Actualizar ubicación')+
          (manualStreet.value.trim()?' · Dirección manual':'')+
          (lines[lines.length-1]?' · '+lines[lines.length-1]:'')+
          (position?.[2]&&position?.[3]||geoTask?"":" · Faltan datos de ubicación. Pulsa Actualizar ubicación.");
        status.textContent='Fotografía adjunta · '+(bytes/1024).toFixed(1)+' KB · '+source+
          (fresh?'':' · Descarga la foto actualizada para conservar los cambios en tu celular.');
      } catch {
        if (attempt === version) {
          original=null;prepared=null;geoTask=null;previous='';automatic=false;
          status.textContent=encoded.value?'No se pudo preparar la nueva foto. Se conserva la fotografía anterior.':'No se pudo preparar la foto. Intenta otra toma o selecciona otra imagen.';
        }
      } finally {
        if (attempt === version) {
          clearTimeout(timer);
          pending.delete(card);
          submit.disabled = pending.size > 0;
          refresh();
          if(encoded.value && !pending.has(card)){
            download.hidden=info.hidden=download.disabled=false;
            if(automatic){
              automatic=false;
              try{saveLocal();}catch{status.textContent+=' · Usa el botón para descargar el JPG.';}
            }
          }
        }
      }
    }
  }
})();
</script>
"""


def concrete_today():
    return datetime.now(timezone(timedelta(hours=-5))).date().isoformat()


def valid_fundida_day(value):
    try:
        return date.fromisoformat(value).isoformat() == value
    except ValueError:
        return False


def concrete_record_type(metadata):
    if metadata.get("tipo_registro") == "muestra" or metadata.get("especimenes") or metadata.get("cantidad_muestras"):
        return "Asentamiento y muestra"
    return "Solo asentamiento"


STRENGTH_AGES = (3, 7, 28, 56)
STRENGTH_DETAILS = (
    ("cliente", "Cliente", "text"), ("obra", "Obra", "text"),
    ("objetivo_mpa", "Resistencia de diseño (MPa)", "text"), ("elemento", "Elemento", "text"),
    ("ejes", "Ejes", "text"),
)


def strength_mpa(value, label):
    value = value.replace(",", ".")
    if not fullmatch(r"[0-9]{1,4}(?:[.][0-9]{1,3})?", value) or Decimal(value) <= 0:
        raise ValueError(f"Ingresa un valor positivo en MPa para {label}.")
    return value


def strength_result(readings, age):
    values = readings.get(str(age))
    if isinstance(values, str):
        return Decimal(values)
    if values and all(values):
        return sum(map(Decimal, values)) / len(values)
    return None


def strength_percent(readings, details, age):
    values = readings.get(str(age))
    target = details.get("objetivo_mpa")
    if not isinstance(values, list) or not all(values) or not target:
        return None
    return strength_result(readings, age) * 100 / Decimal(target)


def strength_needs_56(readings, details):
    percent = strength_percent(readings, details, 28)
    return percent is not None and percent < 100


def visible_strength_result(readings, details, age):
    if age == 56 and not strength_needs_56(readings, details):
        return None
    return strength_result(readings, age)


def save_strength_record(form, username):
    def value(key):
        return form.get(key, [""])[0].strip()

    design, specimen, remision = (value(k) for k in ("diseno", "testigo", "remision"))
    now = local_timestamp()
    day = now[:10]
    if not specimen or len(specimen) > 80 or len(remision) > 80:
        raise ValueError("Revisa el código del testigo y la remisión.")
    if not design or len(design) > 100:
        raise ValueError("Selecciona el diseño de mezcla.")
    details = {key: value(key) for key, _, _ in STRENGTH_DETAILS}
    if any(len(v) > 120 for v in details.values()):
        raise ValueError("Los datos de la muestra admiten hasta 120 caracteres por campo.")
    details["objetivo_mpa"] = strength_mpa(details["objetivo_mpa"], "la resistencia de diseño")
    readings = {}
    for age in STRENGTH_AGES:
        cylinders = [value(f"dia_{age}_{n}") for n in range(1, 4)]
        if any(cylinders):
            readings[str(age)] = [strength_mpa(result, f"el cilindro {n} de {age} días") if result else ""
                                   for n, result in enumerate(cylinders, 1)]
    identifier, revision = value("id"), value("revision")
    with connect(SAMPLES_DB) as db:
        db.execute("BEGIN IMMEDIATE")
        old_readings = {}
        if identifier:
            if not fullmatch(r"[0-9]{1,18}", identifier) or not fullmatch(r"[0-9]{1,12}", revision):
                raise ValueError("Registro o versión inválidos.")
            old = db.execute("SELECT design, readings, cast_day, sample_details FROM concrete_strength WHERE id=?", (identifier,)).fetchone()
            if old is None:
                raise ValueError("El registro ya no está disponible.")
            day = old[2]
            old_details = json.loads(old[3] or "{}")
            old_readings = json.loads(old[1])
            for age, result in old_readings.items():
                if isinstance(result, str) or age in ("1","14"):
                    readings.setdefault(age, result)
        if not strength_needs_56(readings, details):
            if isinstance(readings.get("56"), list):
                raise ValueError("Los cilindros a 56 días se registran cuando el promedio a 28 días no supera el objetivo.")
            if "56" in old_readings:
                readings["56"] = old_readings["56"]
        details["hora"] = old_details.get("hora", "") if identifier else now[11:16]
        registered = db.execute("SELECT 1 FROM concrete_designs WHERE name = ? COLLATE BINARY", (design,)).fetchone()
        if not registered and (not identifier or design != old[0]):
            raise ValueError("Selecciona un diseño registrado.")
        payload = (design, specimen, remision, day, json.dumps(readings), username, json.dumps(details, ensure_ascii=False))
        try:
            if identifier:
                changed = db.execute("""
                    UPDATE concrete_strength SET design=?, specimen=?, remision=?, cast_day=?, readings=?, updated_by=?,
                    sample_details=?, revision=revision+1 WHERE id=? AND revision=?
                """, (*payload, identifier, revision)).rowcount
                if not changed:
                    raise ValueError("Otro usuario modificó el registro. Vuelve a abrirlo.")
            else:
                db.execute("""INSERT INTO concrete_strength
                              (design,specimen,remision,cast_day,readings,updated_by,sample_details)
                              VALUES(?,?,?,?,?,?,?)""", payload)
        except IntegrityError:
            raise ValueError("Ya existe ese testigo para el diseño, remisión y fecha de moldeo.") from None
    return design


def strength_records(design):
    with connect(SAMPLES_DB) as db:
        records = db.execute("""
            SELECT id, design, specimen, remision, cast_day, readings, revision, sample_details
            FROM concrete_strength WHERE design=? ORDER BY cast_day DESC, specimen, id
        """, (design,)).fetchall()
    return [(i, d, s, r, day, json.loads(values), revision, json.loads(details))
            for i, d, s, r, day, values, revision, details in records]


def strength_averages(records, ages):
    averages = []
    for age in ages:
        values = [value for row in records if (value := visible_strength_result(row[5], row[7], age)) is not None]
        averages.append((f"{sum(values) / len(values):.3f}" if values else "", len(values)))
    return averages


def strength_age_columns(records):
    return STRENGTH_AGES if any(strength_needs_56(row[5], row[7]) for row in records) else STRENGTH_AGES[:-1]


def strength_csv(design):
    from csv import writer
    from io import StringIO
    output = StringIO()
    csv = writer(output, delimiter=";")
    records = strength_records(design)
    ages = strength_age_columns(records)
    csv.writerow(("Diseño", "Testigo / serie", "Remisión", "Fecha de moldeo", *(label for _, label, _ in STRENGTH_DETAILS),
                  *(f"{age} días · {column}" for age in ages for column in ("Cilindro 1", "Cilindro 2", "Cilindro 3", "Resultado (MPa)", "Cumplimiento (%)"))))
    def cell(value):
        return "'" + value if value.startswith(("=", "+", "-", "@", "\t", "\r", "\n")) else value
    def number(value):
        return "" if value is None else f"{value:.3f}".replace(".", ",")
    for _, d, specimen, remision, day, readings, _, details in records:
        row = [cell(v) for v in (d, specimen, remision, display_co(day), *(display_co(details.get(key, "")) for key, _, _ in STRENGTH_DETAILS))]
        for age in ages:
            show = age != 56 or strength_needs_56(readings, details)
            raw = readings.get(str(age))
            values = raw if show and isinstance(raw, list) else ("", "", "")
            row.extend([*(v.replace(".", ",") for v in values),
                        number(visible_strength_result(readings, details, age)),
                        number(strength_percent(readings, details, age) if show else None)])
        csv.writerow(row)
    averages = strength_averages(records, ages)
    for label, summary in (("Promedio del diseño", [v.replace(".", ",") for v, _ in averages]),
                           ("Cantidad de registros", [str(n) for _, n in averages])):
        csv.writerow((cell(design), label, "", "", *("" for _ in STRENGTH_DETAILS),
                      *(v for result in summary for v in ("", "", "", result, ""))))
    return output.getvalue().encode("utf-8-sig")


def strength_declines(readings, details):
    prior = None
    declines = []
    for age in STRENGTH_AGES:
        cylinders = readings.get(str(age))
        if not isinstance(cylinders, list) or len(cylinders) != 3:
            continue
        value = visible_strength_result(readings, details, age)
        if value is None:
            continue
        if prior and value < prior[1]:
            declines.append((prior[0], prior[1], age, value))
        prior = age, value
    return declines


def strength_decline_description(decline):
    earlier, before, later, after = decline
    loss = before - after
    return (f"Entre {earlier} y {later} días se registró una disminución de {loss:.4f} MPa "
            f"({loss * 100 / before:.2f} % respecto de la lectura anterior): de {before:.3f} a {after:.3f} MPa.")


def strength_report(design, selected, issued_by):
    records = strength_records(design)
    if selected:
        records = [row for row in records if str(row[0]) == selected]
    if not records:
        return None

    ages = strength_age_columns(records)
    averages = strength_averages(records, ages)
    points = [(age, Decimal(value)) for age, (value, _) in zip(ages, averages) if value]
    tests_28 = [strength_percent(row[5], row[7], 28) for row in records]
    met = sum(value is not None and value >= 100 for value in tests_28)
    low = sum(value is not None and value < 100 for value in tests_28)
    declines = {row[0]: strength_declines(row[5], row[7]) for row in records}
    sections = [
        ("Resumen del control", [
            ("Cobertura", "", f"{len(records)} registros evaluados. A 28 días: {met} alcanzaron el objetivo, "
             f"{low} quedaron por debajo y {len(records)-met-low} carecen de evaluación con tres cilindros y objetivo."),
            ("Alertas de evolución", "", f"{sum(bool(items) for items in declines.values())} registros presentan al menos una disminución entre edades comparables."),
            ("Criterio de lectura", "", "La comparación a 28 días se realiza frente a la resistencia de diseño consignada "
             "en cada registro. El seguimiento a 56 días se habilita cuando el promedio registrado a 28 días no supera el objetivo."),
        ])
    ]
    if not selected:
        sections.append(("Promedios descriptivos por edad", [
            (f"{age} días", "", f"{value} MPa · {count} registros" if value else "Sin resultado registrado.")
            for age, (value, count) in zip(ages, averages)
        ]))
    for record in records:
        identifier, _, specimen, remision, day, readings, _, details = record
        trace = " · ".join(filter(None, (remision, day, details.get("hora"), details.get("cliente"),
                                       details.get("obra"), details.get("elemento"), details.get("ejes"))))
        target = details.get("objetivo_mpa")
        rows = [("Trazabilidad", "", trace),
                ("Resistencia de diseño", "", f"{target} MPa" if target else "Sin consignar.")]
        for age in strength_age_columns([record]):
            result = visible_strength_result(readings, details, age)
            cylinders = readings.get(str(age))
            percent = strength_percent(readings, details, age)
            if result is not None and isinstance(cylinders, list):
                summary = " / ".join(cylinders) + f" MPa · Promedio: {result:.3f} MPa."
                if percent is not None:
                    summary += f" Resultado frente al objetivo: {percent:.3f} %."
            elif result is not None:
                summary = f"{result:.3f} MPa · dato histórico sin desglose de cilindros."
            elif isinstance(cylinders, list):
                summary = "Registro parcial de cilindros. Promedio pendiente."
            else:
                summary = "Sin resultado registrado."
            rows.append((f"Resultado a {age} días", "", summary))
        percent_28 = strength_percent(readings, details, 28)
        if percent_28 is None:
            concept = "Evaluación a 28 días pendiente. Se requiere el promedio de tres cilindros y la resistencia de diseño."
        elif percent_28 < 100:
            concept = f"El promedio a 28 días equivale al {percent_28:.3f} % del objetivo. Revisar el ensayo y su trazabilidad."
            value_56 = visible_strength_result(readings, details, 56)
            concept += (" Seguimiento a 56 días pendiente." if value_56 is None else
                        f" A 56 días se registraron {value_56:.3f} MPa. El resultado se consigna como seguimiento del caso.")
        else:
            concept = f"El promedio a 28 días alcanzó el {percent_28:.3f} % de la resistencia de diseño registrada."
        rows.append(("Concepto técnico", "", concept))
        for decline in declines[identifier]:
            rows.append(("Alerta · Disminución de resistencia", "", strength_decline_description(decline)))
        if declines[identifier] or (percent_28 is not None and percent_28 < 100):
            rows.append(("Verificación del hallazgo", "", "Contrastar códigos y edades de ensayo, condiciones de curado y transporte, "
                         "y registros de laboratorio. Documentar la revisión y la decisión del responsable de calidad."))
        sections.append((f"Testigo o serie {specimen} · registro {identifier:05d}", rows))
    sections.append(("Alcance de la evaluación", [
        ("Disminuciones observadas", "", "Las alertas comparan edades con tres cilindros completos del mismo registro. "
         "Una disminución requiere revisión de la evidencia y por sí sola no demuestra que el concreto colocado haya perdido resistencia."),
        ("Uso del informe", "", "Los promedios agrupados pueden corresponder a conjuntos distintos según la edad. "
         "El informe presenta resultados de seguimiento y la aceptación se evalúa con los criterios del proyecto."),
    ]))
    photo = admin_report_signature(issued_by)
    target = records[0][7].get("objetivo_mpa") if selected else None
    return checklist_pdf(f"Diseño: {design}", None, sections, executive=True,
                         signature_image=pdf_jpeg(photo) if photo else None,
                         resistance_chart=(points, ages[-1], Decimal(target) if target else None))


SITE_STRENGTH="/concreto/resistencias"


def site_sample(db, key):
    if not fullmatch(r"[0-9]{1,18}",key):
        raise ValueError("Selecciona una muestra de obra.")
    row=db.execute("""SELECT id,sample_date,sample_time,remision,elemento,slump,revision,metadata
        FROM samples WHERE deleted_at IS NULL AND id=?""",(int(key),)).fetchone()
    if row:
        meta=json.loads(row[-1])
        if concrete_record_type(meta)=="Asentamiento y muestra":
            return (*row[:-1],meta)
    raise ValueError("La muestra no está disponible. Vuelve a seleccionarla.")


def save_site_results(form):
    def value(key):
        return form.get(key,[""])[0].strip()
    with connect(SAMPLES_DB) as db:
        db.execute("BEGIN IMMEDIATE")
        i,_,_,_,_,_,revision,m=site_sample(db,value("muestra"))
        if str(revision)!=value("revision"):
            raise ValueError("El registro cambió. Vuelve a abrir la muestra antes de guardar.")
        if not m.get("fc_mpa"):
            m["fc_mpa"]=strength_mpa(value("fc_mpa"),"la resistencia de diseño")
        for key in (*CYLINDERS,*WITNESSES):
            if key in WITNESSES and not needs_witnesses(m):
                continue
            raw=value(key).replace(",",".")
            if raw and (len(raw)>14 or not fullmatch(r"[0-9]{1,9}(?:[.][0-9]{1,4})?",raw) or Decimal(raw)<=0):
                raise ValueError("Ingresa resultados positivos en MPa. Deja vacíos los ensayos pendientes.")
            m[key]=raw
        db.execute("UPDATE samples SET metadata=?, revision=revision+1 WHERE id=?",(json.dumps(m,ensure_ascii=False),i))


def site_summary(row):
    i,day,hour,rem,element,reading,revision,m=row
    return [(k,"",v) for k,v in [
        ("Muestra", " · ".join(dict.fromkeys(filter(None,(m.get("codigo_muestra"),rem,day,hour))))),
        ("Cliente",m.get("cliente_muestra")),
        ("Obra",m.get("obra")),
        ("Volumen (m³)",m.get("volumen")),
        ("Cemento (kg/m³)",m.get("cementante_kg_m3")) ,
        ("Elemento y ejes",element_identification(element,m)),
        ("Diseño"," · ".join(filter(None,(m.get("mezcla"),m.get("fc_mpa","")+" MPa" if m.get("fc_mpa") else m.get("resistencia"))))),
        (measurement_settings(m)[0],measured_label(reading,m)),
    ] if v]


def site_report(key,group,user):
    with connect(SAMPLES_DB) as db:
        row=site_sample(db,key)
    m=row[-1]
    if group and not m.get("mezcla"):
        raise ValueError("La muestra no tiene diseño asociado.")
    points,rows=claim_curve(m,row[3],"group" if group else "sample")
    sections=[]
    if not group:
        sections.append(("Muestra de obra",site_summary(row)))
        for age in (*SAMPLE_AGES,56):
            if age==56 and not needs_witnesses(m):continue
            keys=sample_keys(age)
            pct=sample_percent(m,age)
            rows.append((f"Cilindros · {age} días",""," / ".join(m.get(k) or "Pendiente" for k in keys)+" MPa"+(f" · {pct} %" if pct is not None else "")))
        total=sample_total(m)
        rows.append(("Resistencia total de la muestra","",f"{total} %" if total is not None else "Pendiente"))
        rows.extend(("Alerta","",a) for a in sample_alerts(m))
    sections.append(("Seguimiento por diseño" if group else "Resultados de la muestra",rows))
    if points:
        last,val=points[-1]
        note=f"Último promedio disponible a {last} días: {val:.3f} MPa."
        if not group and m.get("fc_mpa"):
            note+=f" Equivale al {val*100/Decimal(m['fc_mpa']):.1f} % de la resistencia de diseño."
        rows.append(("Interpretación","",note+" Indicador de seguimiento de obra. La aceptación se evalúa según la especificación del proyecto."))
    sig=admin_report_signature(user)
    return checklist_pdf((m["mezcla"] if group else row[3])[:48],None,sections,executive=True,
        signature_image=pdf_jpeg(sig) if sig else None,
        resistance_chart=(points,max([28]+[a for a,_ in points]),Decimal(m["fc_mpa"]) if not group and m.get("fc_mpa") else None))



def site_evolution(filters):
    with connect(SAMPLES_DB) as db:
        rows=[json.loads(x[0]) for x in db.execute("SELECT json_remove(metadata,'$.foto_extension','$.foto_aire','$.foto_temperatura') FROM samples WHERE deleted_at IS NULL")]
    def val(k): return filters.get("ev_"+k,[""])[0]
    def target(m):
        try: return Decimal(m.get("fc_mpa") or 0)
        except Exception: return Decimal(0)
    designs=sorted({m.get("mezcla") for m in rows if m.get("mezcla")})
    targets=sorted({target(m) for m in rows if target(m)>0})
    fields=[("familia","Familia",list(DESIGN_FAMILIES.items())),("tipo","Tipo de concreto",[(k,v[0]) for k,v in CONCRETE_TYPES.items()]),("codigo","Diseño",[(d,d) for d in designs]),("resistencia","Resistencia MPa",[(str(t),str(t)) for t in targets]),("edad","Edad",[(str(a),str(a)+" días") for a in (3,7,28,56)])]
    controls="".join('<label>'+label+select_options("ev_"+k,opts,val(k),"Todos")+'</label>' for k,label,opts in fields)
    selected=[m for m in rows if (not val("familia") or (m.get("mezcla") or "").split("-")[0]==val("familia")) and (not val("tipo") or m.get("tipo_concreto")==val("tipo")) and (not val("codigo") or m.get("mezcla")==val("codigo")) and (not val("resistencia") or str(target(m))==val("resistencia"))]
    points=[];percent=[];table=[]
    for age in (3,7,28,56):
        if val("edad") and val("edad")!=str(age):continue
        values=[];pcts=[]
        for m in selected:
            try:
                if age==56 and not needs_witnesses(m):continue
                total=sample_sum(m,age)
                if total is None:continue
                mean=total/3;values.append(mean)
                if target(m)>0:pcts.append(mean*100/target(m))
            except (ValueError,ArithmeticError):continue
        if values:
            avg=sum(values)/len(values);points.append((age,str(avg)));p=sum(pcts)/len(pcts) if pcts else None
            if p is not None:percent.append((age,str(p)))
            table.append(f"<tr><td>{age}</td><td>{len(values)}</td><td>{avg:.2f}</td><td>{format(p,'.2f') if p is not None else '—'}</td></tr>")
    charts=""
    for title,data in (("Evolución MPa",points),("Cumplimiento %",percent)):
        if data:
            encoded=escape(json.dumps(data),quote=True)
            charts+=f'<h3>{title}</h3><canvas class="strength-chart" width="720" height="325" data-strength="{encoded}" data-last-age="{max(28,data[-1][0])}"></canvas>'
    return '<section class="module"><h2>Curvas de evolución filtradas</h2><form method="get" class="sample-form" action="'+SITE_STRENGTH+'">'+controls+'<button>Consultar curvas</button></form>'+charts+'<div class="table-wrap"><table><thead><tr><th>Edad</th><th>Muestras</th><th>MPa</th><th>Cumplimiento %</th></tr></thead><tbody>'+("".join(table) or '<tr><td colspan="4">Sin resultados completos para estos filtros.</td></tr>')+'</tbody></table></div><p>Promedio por edad; porcentaje normalizado por resistencia de cada muestra.</p></section>'

def site_page(token,username,key="",saved=False,error="",form=None,filters=None):
    with connect(SAMPLES_DB) as db:
        options=[(str(i)," · ".join(filter(None,(day,rem,code,element,design)))) for i,day,rem,code,element,design in db.execute("""
            SELECT id,sample_date,remision,json_extract(metadata,'$.codigo_muestra'),
            COALESCE(json_extract(metadata,'$.nombre_muestra'),elemento),json_extract(metadata,'$.mezcla')
            FROM samples WHERE deleted_at IS NULL AND (json_extract(metadata,'$.tipo_registro')='muestra'
            OR COALESCE(json_extract(metadata,'$.cantidad_muestras'),'')!='' OR COALESCE(json_extract(metadata,'$.especimenes'),'')!='')
            ORDER BY sample_date DESC,sample_time DESC,id DESC""")]
        row=site_sample(db,key) if key and any(k==key for k,_ in options) else None
    top=f"""<a class="back" href="/concreto">Volver a Concreto</a>
    <section class="module"><h2>Resistencias en obra</h2>
    <form class="sample-form" method="get" action="{SITE_STRENGTH}">
    <label class="wide">Muestra del registro de asentamiento
    {select_options('muestra',options,key,'Selecciona por fecha, remisión o elemento')}</label>
    <button>Abrir muestra</button></form>
    <a class="back" href="{SITE_STRENGTH}?historico=1">Registros independientes anteriores</a></section>"""
    top+=site_evolution(filters or {})
    if not row:
        return top+CHART_ASSET+('<p>Selecciona una muestra disponible.</p>' if options else
            '<p>Para empezar, marca «Sí» al tomar una muestra en <a href="/concreto/registrar">Registrar Asentamiento Nuevo</a>.</p>')
    i,day,hour,rem,element,reading,revision,m=row
    vals={k:[v] for k,v in m.items() if isinstance(v,str)}
    if form:
        for k in (*CYLINDERS,*WITNESSES,"fc_mpa"):
            if k in form:vals[k]=form[k]
        revision=escape(form.get("revision",[""])[0],quote=True)
    if m.get("fc_mpa"):vals["_stored_fc"]=True
    if not vals.get("fc_mpa",[""])[0]:
        match=fullmatch(r"([0-9]{1,4}(?:[.,][0-9]{1,3})?)\s*MPa",(m.get("resistencia") or "").strip(),flags=2)
        if match:vals["fc_mpa"]=[match[1]]
    notice=f'<p class="error" role="alert">{escape(error)}</p>' if error else '<p class="sample-tip" role="status">Resultados guardados en la muestra.</p>' if saved else ""
    plots=[]
    for scope,title in (("sample","Curva de la muestra"),("group","Promedio del diseño")):
        if scope=="group" and not m.get("mezcla"):continue
        try: points,_=claim_curve(m,rem,scope)
        except ValueError:continue
        if not points:continue
        data=escape(json.dumps([(a,str(v)) for a,v in points]),quote=True)
        link=f'<a href="{SITE_STRENGTH}/pdf?muestra={i}&amp;grupo={int(scope=="group")}">Descargar PDF</a>' if can_build_concrete_report(username) else ""
        plots.append(f'<section class="module"><h2>{title}</h2><canvas class="strength-chart" width="720" height="325" data-site="1" data-strength="{data}" data-last-age="{max(28,points[-1][0])}"></canvas>{link}</section>')
    return top+f"""
    <section class="module">{notice}
    {report_fields([(label,val) for label,_,val in site_summary(row)])}
    <form method="post" action="{SITE_STRENGTH}" id="campos-muestra" class="sample-form">
    <input type="hidden" name="sesion" value="{escape(token,quote=True)}">
    <input type="hidden" name="muestra" value="{i}"><input type="hidden" name="revision" value="{revision}">
    {sample_inputs(vals,results_only=True)}
    <button class="wide">Guardar resultados</button></form></section>
    <script>(()=>{{const sampleBox=document.getElementById('campos-muestra');
    {PERCENT_SCRIPT}
    let dirty=false;
    sampleBox.addEventListener('input',()=>dirty=true);
    sampleBox.addEventListener('submit',()=>dirty=false);
    window.addEventListener('beforeunload',e=>{{if(dirty){{e.preventDefault();e.returnValue='';}}}});
    }})();</script>
    {''.join(plots)}{CHART_ASSET}"""


def strength_page(token, design="", selected="", error="", values=None, saved=False, username=""):
    designs = mix_names()
    with connect(SAMPLES_DB) as db:
        designs = sorted(set(designs) | {row[0] for row in db.execute("SELECT DISTINCT design FROM concrete_strength")},
                         key=str.casefold)
    if not designs:
        return '<a class="back" href="/concreto">Volver a Concreto</a><p>Crea un diseño de mezcla antes de registrar resistencias.</p>'
    design = design if design in designs else designs[0]
    records = strength_records(design)
    editing = next((row for row in records if str(row[0]) == selected), None)
    ages = strength_age_columns(records)
    averages = strength_averages(records, ages)
    options = select_options("diseno", ((name, name) for name in designs), design)
    notice = f'<p class="error" role="alert">{escape(error)}</p>' if error else (
        '<p role="status">Resistencias guardadas.</p>' if saved else "")
    if values is None:
        values = {}
        target = fullmatch(r"([0-9]{1,4}(?:[.,][0-9]{1,3})?)\s*MPa", mix_resistance(design).strip(), flags=2)
        if target:
            values["objetivo_mpa"] = [target[1]]
        if editing:
            i, _, specimen, remision, day, readings, revision, details = editing
            values.update({"id": [str(i)], "testigo": [specimen], "remision": [remision], "fecha": [day], "revision": [str(revision)]})
            values.update({key: [v] for key, v in details.items()})
            if not strength_needs_56(readings, details):
                readings = {age: value for age, value in readings.items() if age != "56"}
            values.update({f"dia_{age}_{n}": [value] for age, cylinders in readings.items()
                           if isinstance(cylinders, list) for n, value in enumerate(cylinders, 1)})
    def attr(name, default=""):
        return escape(values.get(name, [default])[0], quote=True)
    def result_cell(readings, details, age):
        result = visible_strength_result(readings, details, age)
        if result is None:
            return "<td>—</td>"
        percent = strength_percent(readings, details, age)
        if percent is None:
            return f"<td>{result:.2f} MPa<br><small>Histórico</small></td>"
        state = 'is-met' if percent >= 100 else 'is-low' if age == 28 else ''
        return f'<td class="{state}">{result:.2f} MPa<br><small>{percent:.3f} %</small></td>'
    headings = "".join(f'<th scope="col">{age} días</th>' for age in ages)
    inputs = []
    for age in STRENGTH_AGES:
        cells = "".join(
            f'<td><input name="dia_{age}_{n}" inputmode="decimal" maxlength="8" '
            f'aria-label="Cilindro {n}, {age} días, MPa" value="{attr(f"dia_{age}_{n}")}"></td>'
            for n in range(1, 4)
        )
        visibility = ' hidden' if age == 56 and not (editing and strength_needs_56(editing[5], editing[7])) else ''
        inputs.append(f'<tr data-age="{age}"{visibility}><th scope="row">{age} días</th>{cells}'
                      '<td data-mean>—</td><td data-percent>—</td></tr>')
    details_inputs = "".join(
        f'<label>{label}<input type="{kind}" name="{key}" value="{attr(key)}" maxlength="120"'
        f'{" inputmode=decimal required" if key == "objetivo_mpa" else ""}></label>'
        for key, label, kind in STRENGTH_DETAILS
    )
    rows = []
    for i, _, specimen, remision, day, readings, _, details in records:
        path = "/concreto/resistencias?" + urlencode({"diseno": design, "testigo": i})
        cells = "".join(result_cell(readings, details, age) for age in ages)
        warning = '<br><small class="strength-alert">Ensayo a 56 días habilitado</small>' if strength_needs_56(readings, details) else ""
        declines = strength_declines(readings, details)
        if declines:
            warning += '<br><small class="strength-alert">Alerta: disminución entre edades</small>'
        rows.append(f'<tr><th scope="row"><a href="{escape(path, quote=True)}">{escape(specimen)}</a>{warning}</th>'
                    f'<td>{escape(remision or "—")}</td><td>{escape(day)}</td>{cells}</tr>')
    mean = "".join(f'<td>{escape(value or "—")}<br><small>n={count}</small></td>' for value, count in averages)
    charts = [("Curva grupal del diseño", [(age, value) for age, (value, _) in zip(ages, averages) if value], ages[-1])]
    if editing:
        readings, details = editing[5], editing[7]
        individual_ages = strength_age_columns([editing])
        points = [(age, str(value)) for age in individual_ages
                  if (value := visible_strength_result(readings, details, age)) is not None]
        charts.insert(0, (f"Curva individual · {editing[2]}", points, individual_ages[-1]))
    graphs = "".join(
        f'<section class="module"><h2>{escape(title)}</h2><canvas class="strength-chart" width="720" height="325" '
        f'data-strength="{escape(json.dumps(points), quote=True)}" data-last-age="{last_age}" '
        f'aria-label="{escape(title, quote=True)}. Consulta los valores en la tabla."></canvas>'
        '<p>El origen a 0 días es una referencia gráfica.</p></section>'
        for title, points, last_age in charts if points
    )
    export = "/concreto/resistencias/csv?" + urlencode({"diseno": design})
    report_url = "/concreto/resistencias/pdf?" + urlencode({"diseno": design})
    report_links = ""
    if records and can_build_concrete_report(username):
        report_links = f'<a href="{escape(report_url, quote=True)}">Descargar PDF por diseño</a>'
        if editing:
            individual_url = report_url + "&testigo=" + str(editing[0])
            report_links += f'<a href="{escape(individual_url, quote=True)}">Descargar PDF del testigo</a>'
    new_url = "/concreto/resistencias?" + urlencode({"diseno": design})
    new_link = f'<a class="back" href="{escape(new_url, quote=True)}">Registrar otro testigo</a>' if editing else ""
    empty = f'<tr><td colspan="{len(ages)+3}">Aún no hay resultados para este diseño.</td></tr>'
    return f"""
<a class="back" href="/concreto">Volver a Concreto</a>
<section class="module">
<h2>Seguimiento de resistencias por diseño</h2>{notice}
<form method="get" class="report-actions"><label>Diseño de mezcla{options}</label><button>Consultar</button>
<a href="{escape(export, quote=True)}">Descargar CSV para Excel</a>{report_links}</form>
<div class="table-wrap"><table><thead><tr><th>Testigo o serie</th><th>Remisión</th><th>Moldeo</th>{headings}</tr></thead>
<tbody>{''.join(rows) or empty}</tbody>
<tfoot><tr><th colspan="3">Promedio registrado (MPa)</th>{mean}</tr></tfoot></table></div>
<p>Selecciona un testigo para consultar sus datos y su curva individual. n indica los registros que aportan al promedio de cada edad.</p>
</section>
{graphs}
<section class="module">
<h2>{"Editar testigo o serie" if attr("id") else "Registrar testigo o serie"} · {escape(design)}</h2>
{new_link}
<form id="strength-form" class="sample-form" action="/concreto/resistencias" method="post">
<input type="hidden" name="sesion" value="{escape(token, quote=True)}">
<input type="hidden" name="diseno" value="{escape(design, quote=True)}">
<input type="hidden" name="id" value="{attr('id')}"><input type="hidden" name="revision" value="{attr('revision')}">
<label>Código del testigo o serie<input name="testigo" value="{attr('testigo')}" required maxlength="80"></label>
<label>Remisión<input name="remision" value="{attr('remision')}" maxlength="80"></label>
{details_inputs}
<p class="system-stamp">Fecha de moldeo: {display_co(attr('fecha', concrete_today()))} · Hora: {attr('hora', local_timestamp()[11:16])} · Asignadas por el sistema</p>
<p class="wide">Cumplimiento = promedio de los tres cilindros de la edad ÷ resistencia de diseño × 100.</p>
<div class="wide table-wrap"><table><thead><tr><th>Edad</th><th>Cilindro 1 (MPa)</th><th>Cilindro 2 (MPa)</th>
<th>Cilindro 3 (MPa)</th><th>Promedio (MPa)</th><th>Cumplimiento</th></tr></thead><tbody>{''.join(inputs)}</tbody></table></div>
<p class="wide strength-alert" id="strength-56-alert" role="alert" hidden>El promedio a 28 días no supera el objetivo. Se habilita el registro de los tres cilindros a 56 días.</p>
<div class="wide"><button type="submit">Guardar resistencias (MPa)</button></div>
</form></section>
{CHART_ASSET}
"""


STRENGTH_CHART_SCRIPT = r"""
<script>
const strengthForm = document.getElementById('strength-form');
if (strengthForm) {
  const rows = Array.from(strengthForm.querySelectorAll('tr[data-age]'));
  function toThousandths(raw) {
    const value = raw.trim().replace(',', '.');
    return /^[0-9]{1,4}(?:[.][0-9]{1,3})?$/.test(value) && Number(value) > 0
      ? Math.round(Number(value) * 1000) : null;
  }
  function refreshStrength() {
    const target = toThousandths(strengthForm.elements.objetivo_mpa.value);
    let testAt56 = false;
    for (const row of rows) {
      const age = Number(row.dataset.age);
      const inputs = Array.from(row.querySelectorAll('input'));
      if (age === 56) {
        row.hidden = !testAt56;
        inputs.forEach(input => { input.disabled = !testAt56; });
      }
      const values = inputs.map(input => toThousandths(input.value));
      const complete = values.every(value => value !== null) && !row.hidden;
      const sum = complete ? values.reduce((a, b) => a + b, 0) : null;
      const percent = target && sum !== null ? 100 * sum / (3 * target) : null;
      const below = percent !== null && sum < 3 * target;
      if (age === 28) testAt56 = percent !== null && sum < 3 * target;
      row.querySelector('[data-mean]').textContent = sum === null ? '—' : (sum / 3000).toFixed(3);
      const cell = row.querySelector('[data-percent]');
      cell.textContent = percent === null ? '—' : percent.toFixed(3) + ' %';
      cell.classList.toggle('is-met', percent !== null && !below);
      cell.classList.toggle('is-low', age === 28 && below);
    }
    document.getElementById('strength-56-alert').hidden = !testAt56;
  }
  strengthForm.addEventListener('input', refreshStrength);
  strengthForm.addEventListener('submit', refreshStrength);
  refreshStrength();
}
for (const canvas of document.querySelectorAll('.strength-chart')) {
  const ctx = canvas.getContext('2d');
  if (!ctx) continue;
  const lastAge = Number(canvas.dataset.lastAge);
  const ages = [0,3,7,28,56].filter(age => age <= lastAge);
  const points = [[0, 0], ...JSON.parse(canvas.dataset.strength).map(([age, value]) => [age, Number(value)])];
  const max = Math.max(5, Math.ceil(Math.max(...points.map(p => p[1])) / 5) * 5);
  const x = age => 64 + age * 616 / lastAge;
  const y = value => 245 - 205 * value / max;
  ctx.font = '14px system-ui';
  ctx.fillStyle = '#542900';
  ctx.fillText('Resistencia (MPa)', 12, 20);
  ctx.fillText('Edad (días)', 600, 304);
  for (let i = 0; i <= 5; i += 1) {
    const value = max * i / 5;
    ctx.strokeStyle = '#edc9a8';
    ctx.beginPath(); ctx.moveTo(64, y(value)); ctx.lineTo(696, y(value)); ctx.stroke();
    ctx.fillText(String(value), 14, y(value) + 4);
  }
  for (const age of ages) {
    const baseline = age === 1 ? 285 : 267;
    ctx.beginPath(); ctx.moveTo(x(age), 245); ctx.lineTo(x(age), 251); ctx.stroke();
    ctx.fillText(String(age), x(age) - 4, baseline);
  }
  ctx.strokeStyle = '#a94700';
  ctx.lineWidth = 3;
  ctx.beginPath();
  points.forEach(([age, result], index) => index ? ctx.lineTo(x(age), y(result)) : ctx.moveTo(x(age), y(result)));
  ctx.stroke();
  for (const [age, result] of points.slice(1)) {
    ctx.fillStyle = '#a94700';
    ctx.beginPath(); ctx.arc(x(age), y(result), 5, 0, 2 * Math.PI); ctx.fill();
  }
}
</script>
"""


SAMPLE_AGES = (3,7,28)
CYLINDERS = tuple(f"mpa_{age}_{n}" for age in SAMPLE_AGES for n in (1,2,3))
WITNESSES = ("testigo56_1","testigo56_2","testigo56_3")
SAMPLE_NUMBERS = ("volumen","cementante_kg_m3","fc_mpa",*CYLINDERS)


def sample_keys(age):
    return WITNESSES if age==56 else tuple(f"mpa_{age}_{i}" for i in (1,2,3))


def sample_sum(meta,age):
    keys=sample_keys(age)
    if all(meta.get(k) for k in keys):
        values=[Decimal(meta[k]) for k in keys]
        if min(values)>0:
            return sum(values)


def sample_percent(meta,age):
    total=sample_sum(meta,age)
    target=Decimal(meta.get("fc_mpa") or 0)
    if total is not None and target>0:
        return (total*100/(3*target)).quantize(Decimal("1"),rounding="ROUND_HALF_UP")


def sample_total(meta):
    if needs_witnesses(meta) and sample_sum(meta,56) is not None:
        return sample_percent(meta,56)
    return sample_percent(meta,28)


def needs_witnesses(meta):
    total=sample_sum(meta,28)
    target=Decimal(meta.get("fc_mpa") or 0)
    return total is not None and target>0 and total<3*target


def sample_alerts(meta):
    means={}
    for age in SAMPLE_AGES+(56,):
        if age==56 and not needs_witnesses(meta):
            continue
        keys=sample_keys(age)
        if all(meta.get(k) for k in keys):
            means[age]=sum(Decimal(meta[k]) for k in keys)/len(keys)
    messages=[]
    for early,late in ((3,7),(7,28),(28,56)):
        if early in means and late in means and means[late]<means[early]:
            messages.append(f"Involución de {early} a {late} días. El promedio bajó de {means[early].normalize():f} a {means[late].normalize():f} MPa.")
    if needs_witnesses(meta):
        messages.append("El promedio de los tres cilindros a 28 días no alcanza el 100 % de la resistencia de diseño. Se habilita el seguimiento a 56 días.")
    return messages


def sample_inputs(values,results_only=False):
    def control(key,label):
        v=escape(values.get(key,[WORK_SITE if key=="obra" else ""])[0],quote=True)
        attrs='inputmode="decimal" maxlength="14"' if key in (*SAMPLE_NUMBERS,*WITNESSES) else 'maxlength="160"'
        return f'<label>{label}<input {attrs} name="{key}" value="{v}"></label>'
    tests="".join(f'<fieldset class="wide sample-group sample-form"><legend>Fallo a {age} días</legend>'
                  + "".join(control(f"mpa_{age}_{n}",f"Cilindro {n} (MPa)") for n in (1,2,3))
                  + f'<div class="wide sample-tip">% de resistencia · <strong id="pct-{age}" aria-live="polite">Pendiente</strong></div></fieldset>' 
                  for age in SAMPLE_AGES)
    intro=f"""
    {control("cliente_muestra","Cliente")}{control("obra","Obra")}
    <div id="sample-design"></div>{control("volumen","Volumen (m³)")}
    {control("cementante_kg_m3","Cemento (kg/m³)")}{control("fc_mpa","Resistencia de diseño (MPa)")}
    """
    if results_only:
        intro=(f'<input type="hidden" name="fc_mpa" value="{escape(values["fc_mpa"][0],quote=True)}">'
               if values.get("fc_mpa",[""])[0] and values.get("_stored_fc") else
               control("fc_mpa","Resistencia de diseño (MPa)"))
    return f"""
    {intro}
    <p class="wide sample-tip">El porcentaje de cada edad se calcula al completar los tres cilindros. Los testigos de 56 días se habilitan si el promedio a 28 días es menor o igual a la resistencia de diseño.</p>
    {tests}
    <div class="wide sample-tip" style="background:#993b00;color:white">% total de la muestra · <strong id="pct-total" aria-live="polite">Pendiente</strong></div>
    <div class="wide" id="sample-alerts" role="alert" style="white-space:pre-line;color:#a12400;background:#fff0ea;border-left:4px solid #c43100;padding:1rem;font-weight:bold" hidden></div>
    <fieldset class="wide sample-group sample-form" id="witnesses" hidden disabled>
    <legend>Testigos · 56 días</legend>
    <div class="wide" role="alert" style="color:#ad2800;font-weight:bold" id="witness-alert"></div>
    {"".join(control(key,f"Testigo {i} (MPa)") for i,key in enumerate(WITNESSES,1))}
    </fieldset>
"""


SAVE_SCRIPT = """  const saveBtn=document.getElementById('guardar'), record=saveBtn.form, notice=document.getElementById('save-status');
  let dirty=false,sending=false;
  function warn(message){
    notice.hidden=false;
    notice.textContent=message;
  }
  function modified(){dirty=true;}
  for(const name of ['input','change','photochange'])record.addEventListener(name,modified,true);
  record.addEventListener('click',e=>{if(e.target.closest('button[type="button"]')) modified()});
  record.addEventListener('pointerdown',e=>{if(e.target.closest('.measure-photo'))modified()});
  window.addEventListener('beforeunload',e=>{if(dirty){e.preventDefault();e.returnValue='';}});
  record.addEventListener('invalid',e=>{
    dirty=true;
    warn('No se guardó. Revisa el campo señalado.');
    if(!record.querySelector(':invalid:not(fieldset)') || e.target===record.querySelector(':invalid:not(fieldset)'))
      window.alert('No se guardó el registro. '+e.target.validationMessage);
  },true);
  record.addEventListener('submit',async e=>{
    e.preventDefault();
    if(sending || saveBtn.disabled)return;
    const body=new URLSearchParams();
    for(const [k,v] of new FormData(record))if(typeof v==='string')body.append(k,v);
    dirty=sending=true;
    record.inert=true;saveBtn.disabled=true;
    warn('Guardando registro…');
    const controller=new AbortController(), timer=setTimeout(()=>controller.abort(),60000);
    try{
      const res=await fetch(record.action,{method:'POST',body,headers:{'X-Registro':'muestra'},signal:controller.signal});
      if(res.status===204 && res.headers.get('X-Registro')==='guardado'){
        dirty=false;
        warn('Registro guardado.');
        location.replace('/concreto/registros?fecha='+encodeURIComponent(res.headers.get('X-Fecha-Registro') || record.elements.fecha.value)+'&guardado=1');
        return;
      }
      if(res.status===400 && res.headers.get('Content-Type')?.startsWith('text/plain'))warn('No se guardó. '+await res.text());
      else if(res.status===403)warn('No se guardó. Revisa tu sesión y los permisos de tu cuenta.');
      else if(res.status===413)warn('No se guardó. Reduce el tamaño de las fotografías.');
      else warn('No se confirmó el guardado. Consulta el historial antes de volver a enviar.');
    }catch{
      warn('No se confirmó el guardado. Revisa la conexión y consulta el historial antes de repetir el envío.');
    }finally{
      clearTimeout(timer);
      if(dirty){
        sending=false;record.inert=false;saveBtn.disabled=false;
        window.alert(notice.textContent);
      }
    }
  });
"""

PERCENT_SCRIPT = """
  function percentages(){
    const read=k=>Math.round(Number(sampleBox.querySelector('[name="'+k+'"]').value.trim().replace(',','.'))*10000);
    const target=read('fc_mpa'), rates=[], means={}, alerts=[];
    let allow56=false;
    for(const age of [3,7,28]){
      const tests=[1,2,3].map(n=>read('mpa_'+age+'_'+n));
      const complete=tests.every(x=>Number.isFinite(x)&&x>0);
      const sum=tests.reduce((x,y)=>x+y,0);
      const rate=complete && Number.isFinite(target) && target>0 ? Math.round(sum*100/(3*target)) : null;
      if(complete)means[age]=sum/30000;
      if(age===28)allow56=rate!==null && sum<3*target;
      if(rate!==null) rates.push(rate);
      document.getElementById('pct-'+age).textContent=rate===null?'Pendiente':rate+' %';
    }
    let total=means[28]!==undefined && target>0 ? Math.round(means[28]*1000000/target):null;
    document.getElementById('pct-total').textContent=total===null?'Pendiente':total+' %';
    const group=document.getElementById('witnesses');
    group.hidden=group.disabled=!allow56;
    const witnesses=[1,2,3].map(i=>read('testigo56_'+i));
    if(!group.hidden && witnesses.every(x=>Number.isFinite(x)&&x>0)){
      means[56]=witnesses.reduce((a,b)=>a+b,0)/30000;
      total=Math.round(witnesses.reduce((a,b)=>a+b,0)*100/(3*target));
      document.getElementById('pct-total').textContent=total+' %';
    }
    const totalPanel=document.getElementById('pct-total').parentElement;
    const finalMean=means[56]!==undefined?means[56]:means[28];
    totalPanel.style.background=total===null?'#993b00':finalMean*10000>=target?'#166534':'#b91c1c';
    const fmt=v=>v.toLocaleString('es-CO',{maximumFractionDigits:6});
    for(const [a,b] of [[3,7],[7,28],[28,56]]){
      if(means[b]<means[a])alerts.push('Involución de '+a+' a '+b+' días. El promedio bajó de '+fmt(means[a])+' a '+fmt(means[b])+' MPa.');
    }
    if(!group.hidden)alerts.push('El promedio a 28 días no alcanza el 100 % de la resistencia de diseño.');
    const panel=document.getElementById('sample-alerts');
    panel.hidden=!alerts.length;
    panel.textContent=alerts.join(String.fromCharCode(10));
    const missing=Array.from(group.querySelectorAll('input')).filter(el=>!(read(el.name)>0)).length;
    document.getElementById('witness-alert').textContent=group.hidden?'':missing
      ? 'Ensaya los tres testigos a los 56 días. Resultados pendientes: '+missing+'. Puedes guardar y completar después.'
      : 'Tres resultados ingresados. El resultado total se actualiza con el promedio de los tres testigos.';
  }
  sampleBox.addEventListener('input',percentages);
  percentages();
"""
SAMPLE_SCRIPT = """
  const sampleBox=document.getElementById('campos-muestra');
  const design=formDesign();
  function formDesign(){return document.querySelector('select[name="mezcla"]').closest('label')}
  const home=document.createComment('Diseño');
  design.before(home);
""" + PERCENT_SCRIPT


ASC_TEMPLATE_XLSX = "UEsDBBQAAAAIAE2Aml1Gx01IlQAAAM0AAAAQAAAAZG9jUHJvcHMvYXBwLnhtbE3PTQvCMAwG4L9SdreZih6kDkQ9ip68zy51hbYpbYT67+0EP255ecgboi6JIia2mEXxLuRtMzLHDUDWI/o+y8qhiqHke64x3YGMsRoPpB8eA8OibdeAhTEMOMzit7Dp1C5GZ3XPlkJ3sjpRJsPiWDQ6sScfq9wcChDneiU+ixNLOZcrBf+LU8sVU57mym/8ZAW/B7oXUEsDBBQAAAAIAE2Aml1EROUA+QAAACsCAAARAAAAZG9jUHJvcHMvY29yZS54bWzNksFqwzAMhl9l+J4odkZaTJpLy04bDBbY2M3YamsaJ8bWSPr2S7I23dgeYEdLvz99ApXaS90FfA6dx0AW493gmjZK7TfsSOQlQNRHdCqmY6Idm/suOEXjMxzAK31SBwSRZQU4JGUUKZiAiV+IrCqNljqgoi5c8EYveP8RmhlmNGCDDluKwFMOrJom+vPQlHADTDDC4OJXAc1CnKt/YucOsEtyiHZJ9X2f9vmcG3fg8Pb0+DKvm9g2kmo1jr+ilXT2uGHXya/5dlc/sEpkoki4SPi65muZr+R9/j65/vC7CbvO2L39F8aiqAWXmZBi9c34KliV8Osuqk9QSwMEFAAAAAgATYCaXZlcnCMQBgAAnCcAABMAAAB4bC90aGVtZS90aGVtZTEueG1s7Vpbc9o4FH7vr9B4Z/ZtC8Y2gba0E3Npdtu0mYTtTh+FEViNbHlkkYR/v0c2EMuWDe2STbqbPAQs6fvORUfn6Dh58+4uYuiGiJTyeGDZL9vWu7cv3uBXMiQRQTAZp6/wwAqlTF61WmkAwzh9yRMSw9yCiwhLeBTL1lzgWxovI9bqtNvdVoRpbKEYR2RgfV4saEDQVFFab18gtOUfM/gVy1SNZaMBE1dBJrmItPL5bMX82t4+Zc/pOh0ygW4wG1ggf85vp+ROWojhVMLEwGpnP1Zrx9HSSICCyX2UBbpJ9qPTFQgyDTs6nVjOdnz2xO2fjMradDRtGuDj8Xg4tsvSi3AcBOBRu57CnfRsv6RBCbSjadBk2PbarpGmqo1TT9P3fd/rm2icCo1bT9Nrd93TjonGrdB4Db7xT4fDronGq9B062kmJ/2ua6TpFmhCRuPrehIVteVA0yAAWHB21szSA5ZeKfp1lBrZHbvdQVzwWO45iRH+xsUE1mnSGZY0RnKdkAUOADfE0UxQfK9BtorgwpLSXJDWzym1UBoImsiB9UeCIcXcr/31l7vJpDN6nX06zmuUf2mrAaftu5vPk/xz6OSfp5PXTULOcLwsCfH7I1thhyduOxNyOhxnQnzP9vaRpSUyz+/5CutOPGcfVpawXc/P5J6MciO73fZYffZPR24j16nAsyLXlEYkRZ/ILbrkETi1SQ0yEz8InYaYalAcAqQJMZahhvi0xqwR4BN9t74IyN+NiPerb5o9V6FYSdqE+BBGGuKcc+Zz0Wz7B6VG0fZVvNyjl1gVAZcY3zSqNSzF1niVwPGtnDwdExLNlAsGQYaXJCYSqTl+TUgT/iul2v6c00DwlC8k+kqRj2mzI6d0Js3oMxrBRq8bdYdo0jx6/gX5nDUKHJEbHQJnG7NGIYRpu/AerySOmq3CEStCPmIZNhpytRaBtnGphGBaEsbReE7StBH8Waw1kz5gyOzNkXXO1pEOEZJeN0I+Ys6LkBG/HoY4SprtonFYBP2eXsNJweiCy2b9uH6G1TNsLI73R9QXSuQPJqc/6TI0B6OaWQm9hFZqn6qHND6oHjIKBfG5Hj7lengKN5bGvFCugnsB/9HaN8Kr+ILAOX8ufc+l77n0PaHStzcjfWfB04tb3kZuW8T7rjHa1zQuKGNXcs3Ix1SvkynYOZ/A7P1oPp7x7frZJISvmlktIxaQS4GzQSS4/IvK8CrECehkWyUJy1TTZTeKEp5CG27pU/VKldflr7kouDxb5OmvoXQ+LM/5PF/ntM0LM0O3ckvqtpS+tSY4SvSxzHBOHssMO2c8kh22d6AdNfv2XXbkI6UwU5dDuBpCvgNtup3cOjiemJG5CtNSkG/D+enFeBriOdkEuX2YV23n2NHR++fBUbCj7zyWHceI8qIh7qGGmM/DQ4d5e1+YZ5XGUDQUbWysJCxGt2C41/EsFOBkYC2gB4OvUQLyUlVgMVvGAyuQonxMjEXocOeXXF/j0ZLj26ZltW6vKXcZbSJSOcJpmBNnq8reZbHBVR3PVVvysL5qPbQVTs/+Wa3InwwRThYLEkhjlBemSqLzGVO+5ytJxFU4v0UzthKXGLzj5sdxTlO4Ena2DwIyubs5qXplMWem8t8tDAksW4hZEuJNXe3V55ucrnoidvqXd8Fg8v1wyUcP5TvnX/RdQ65+9t3j+m6TO0hMnHnFEQF0RQIjlRwGFhcy5FDukpAGEwHNlMlE8AKCZKYcgJj6C73yDLkpFc6tPjl/RSyDhk5e0iUSFIqwDAUhF3Lj7++TaneM1/osgW2EVDJk1RfKQ4nBPTNyQ9hUJfOu2iYLhdviVM27Gr4mYEvDem6dLSf/217UPbQXPUbzo5ngHrOHc5t6uMJFrP9Y1h75Mt85cNs63gNe5hMsQ6R+wX2KioARq2K+uq9P+SWcO7R78YEgm/zW26T23eAMfNSrWqVkKxE/Swd8H5IGY4xb9DRfjxRiraaxrcbaMQx5gFjzDKFmON+HRZoaM9WLrDmNCm9B1UDlP9vUDWj2DTQckQVeMZm2NqPkTgo83P7vDbDCxI7h7Yu/AVBLAwQUAAAACABNgJpdUDrs6GgHAAA8HwAAGAAAAHhsL3dvcmtzaGVldHMvc2hlZXQxLnhtbLVZa3PiOhL9KypuZiqzlRuwgJBxQqocHoGE1/DIY75sOVgQ3RjLa4shub9+W5JtCFgOd9idqiG4j06rW0eWUOtyxYLX8IUQjt4WrhdWcy+c+2Y+H05fyMIOT5lPPEBmLFjYHB6DeT70A2I7krRw87hQOMsvbOrlri6lbRBcXbIld6lHBgEKl4uFHbxfE5etqjkjFxuGdP7ChSF/denbczIifOJD+xnlYzYAQ4TlE58OXRAvpMxDAZlVc5ZhWlZZNJEt7ilZhRvfUfjCVjcBdToQB6RVyCGR6jNjrwJuO8IkuvYIehv5LoVgijn0vv7Kmd8hM14jrlvN1Us5ZE85/UUGwKjmnhnnbCGTgJS4zcE2C9jfxJMREZdAYwjVl63BlWqagilPoic9GvWjAlABWWIo/xONxCd+f4e4T5f5ZLQ3v8cqNOWUAUmf7ZDUmPtAHf5SzZ3nkENm9tLlQ7ZqkWgaSCGnzA3lJ1qpthh6nC5DCCciw/OCeuqv/RZNkX0IOCLgLQJ0nE4oRoTiNgFrCKWIUNomFDWEckQo7xvSWUQ42yZ81xAqEaGybw/nEeF8i1AsaQjfI8L37R4qOuEKsXKFfaUzErG31dZqYcRyGzt6aymx4Mbeihux5MaO5lpKLLqxo7qWEstu7OiupcTCGzvKaymx9Ma29npKLL6xo76OgmP18bb6ekqsPt5bfZy87Hurj2P18Y76utcXx+rjvdXHsfp4b/VxrD7eW30cq4+l+nm1qsoluW5z++oyYCsUyPZi6S2fxX6SxRj2xalocS0WfNkQrNQTO/qIB4BScMivrFHtz2b/z0IFiX95+Tls3LRH42Ef1RuoO2nAV2u0ATcbtZb17/710LrMc4hNOMpP4T/ElASGVWDrRWcnMAvLwLAmsJpLicfJxy5URtnE/nNgp7Bq2aw6DcnXP3DJuGAp5Ho2+Z65S/hdg44XX/8wKt8vvqW4aHySLgEHnKHj13k+w0sz28uQhDTkxJtSGzZo5KyTQsfdgZ3m8eYzjwsaUuGkeOGl0FvZ9BYLZCQwAdJEaWezG240Ku+I/EXCFAe32Q66xKHTjOjvPkt+DsMZKH4KvZNNLyIHqMXKhZ0W+iCbXMkkj7PJ+DyT/ZjN/gJycdsVurk2WiwJjEGaek/Zbspn6yAQTOnz4gUagy86Z2HGylGMVo6CduXoFGW/Rd2rRN1TZGgnfHcPNtaye3uwi1p2P5v9BU5FyQucNmUOSvzHQYkPD0p8dFji44MSnxyU+P1BiT8clvjTQYn/PChxy/rdzD+8z6Vkwy9JdyXpTlQa1ju6FqlpkboWaWiRpha50SItLdLWIrda5E6LdLRIV4v0tEhfIeVdZKDl/NAiQy0y0vYz1nImWuReizxo+3nUIk9abz+1iJU6ST/M53Iyn8uy6VnKfNYiNS1S1yINLdLUIjdapKVF2lrkVovcaZGOFulqkZ4W6Ze181nL+aFFhlpkpO1nrOVMtMi9FnnQ9vOoRZ603n5qESt1kqr5nN84TkYFWsajKqKqJ3bY9JU4onCoiq/KOvHcbbtgyzMme/4LWigr9UISiAKhOn6qx9a7TwLYSV6V0V5y1qQuJ+osG06JZweUKQeqXl0ThytPNXcgAE42LcrrpsWnvxgf288u2eQkYUROVezJcwKHLIgr2gsSzGXVNERTtvS4LMVsmFUJ+wmbloU/tFfAtahtG2kANq+LKfZHbD6m2evYrKfZm9hsptkH2BylBXSLzdu09i1sttLsHWz20/yMsfmQZrdgJNL81LBZS7PfYPMmzd7AZiPNfofNuzR7G5ttac+vFRNVFs+hYi7bripic+rN49L3U0loUyidlytnYjmfDZcuHFJhblZz5M2H32TijgLmEszFgPJ3+T46bzNx4yCOIWLSLF37qtcfH1u9+vFRs/R1zi8KJ7X+pDc+PhqXzKP70rdq8aTb7iWPqskQmtSPR5NuYj8ByOUXVYUU/wXewPQNflTF/cBbK0PcK9TzJFS8EWq72RgO+0MZ7k6UkQGG5Qh2QGGx7htD66axtokIE2PE/HbStDqjRmqg+VQBPtFlUDJH/0iWs31z7UDEvc1coauj4cdUI9OHTCPe/zxTGMGHf5RpZd9M14ntyLyt34dMI97vZOrAHnJvuxT+ArZeLnPbUOr7J2/56gHz62zlRfsJW7U9f8m7MA7yGjEyNoKABYlR7B+uy1bXru29ykcicNjFmctgs0K2s6BwtEJwQkE+CyHyXyxEIUUcBlicvJYutx0w2WizYgKjzhbEobaHiIuMQgF9QQwtiMfC01wkkipNrJUwroQE/7e14KQ96k26143h8RO0eVI9rDUyQJuPI71jCNUVbdcO5rBnIpfMQKHCaQUWtkDVV9QDZ74cSnWDqCrMxHbEBl04LYv9kvH4YX3tu/QRzFPicdlXNQeKOOHU9glMYfgMRvRvIlcmeTUcV3QK0XNS/AaHTmCvxHsib7LNYJ+7bDab0Smps6kownJ1mR0QV6X9Qv0QUjQpvDlB21F3nsmF+dV/AVBLAwQUAAAACABNgJpdbO5yV1gBAAA9AwAAGAAAAHhsL2RyYXdpbmdzL2RyYXdpbmcxLnhtbK1T22rDMAz9leAPmNPBSglOYCxs9GUr+wPVURqDb8juZX8/awkd7Gmse9IRko50DrY6p56qi7M+tWLKOTZSJj2hg3QXIvpSGQM5yCWlgxwIzsYfnJX3db2WKRLCkCbE3M8V0ang8QmtffR6CtSpkYLrlA62q5XkwPhtHJeUkaJw5pQD46W6ICVnCrzkSl9asd48bOpaVPrjimWnotGd8qed0buyVL+edlSZoRUrUXlw2IqtgwNWJR0waWpF6cxHQp7lbp4rUF4p9tbEZ2PLvdAwnk1q4A82OTBeLPP0m/kwjkZjH/TRoc8zCaGFbIJPk4mpqE8ZcpEVyfgsKmrQ7bHope2wYk3QpEyY9XTr3Uw1Fh/eUWc26Epc8LdHKbJn0ERK+QWDu9ktJipqytJZjfX/IYRZe0hTdQLbihSsGcQsyvoSZhXy6y1pa4r3PWTghh+PWvK36T4BUEsDBBQAAAAIAE2Aml2oQ+xnjgAAAO0AAAAjAAAAeGwvZHJhd2luZ3MvX3JlbHMvZHJhd2luZzEueG1sLnJlbHONzzsKwzAQBNCriD2A106RIkiu0rgNvsAirz6J9UFSwLl9DGkcSJFyGHjDyBuv1HyK1flcxRbWWBW41vIFsWrHgWqXMse9MakEanssFjPpB1nGU9+fsRwNGOXRFPMr8z9iMsZrvib9DBzbDxh92BdBzFQsNwW4rRh48fQphu6e2YKYFgVlWgbAUeLXu/ENUEsDBBQAAAAIAE2Aml139yKFjQAAAPMAAAAjAAAAeGwvd29ya3NoZWV0cy9fcmVscy9zaGVldDEueG1sLnJlbHONzzsKwzAQBNCriD2A106RIsiu0rgNvsAirz7E+iDJxLl93CQ4kCLlzMCDkTdeqLoYinWpiM0vofRga00XxKIseypNTBz2Rcfsqe4xG0yk7mQYT217xnw0YJBHU0zPxP+IUWun+BrV6jnUHzDOmR4uGBATZcO1B9yWd/lZu2Z3QYxzD3mcO8BB4tfH4QVQSwMEFAAAAAgATYCaXVUByNf5FAAAgRUAABQAAAB4bC9tZWRpYS9pbWFnZTEuanBlZ5VYB1DTz7b+UUInEKRD6BFCU5pILxZ6SegdRRCQ3kUDUhSUDiGINFECBOmQ0AQUpAtK7yBdQDrSIn8u/3fvnbnz5r03887O7Jxvvtlvz5w9uztzLiYufgCMund17gIkJABAcjmAi2ngFkBOdmmkf8/k5OQgChoKChCIgo6KmpIGTMcABtPR0zNAWK8wMLJA6OmvcF5hYWPn4OBgYOKCcrFDWdk52P8WIblcSgGioKWgoGVnpGdk/3/bxScAQgUUATFkJAIAKYSEDEJy8QWA/h0miOTveP9t1KQgCkoqcrK/6duMAAkZOQkpGYiMgo6C7JK99MkBEAWEkomf6ooUs4C0BgJ5L4KFVfO+bwq7oIjMLVO/oPT8mmFqtpsmLgFRtW2XKpyX8qRk/7HFpQzoUofikpOGAKQkfyfnMif/5i4piJQGiIkfceWeL7O0ZkrVLoVA/uCCoBAy4vPFFEB3qUUKIYMAasDOBhJNisYCWLg6XNeY5r8BkCxWBATXJdFFPkOi3zL/J+BB/wuZQ3o/FsX7skF7+qSDR1cKThHv5Cpu2HzhwWRRrgboCFcCaesm7A3KEtqeMIzLlavtdepBgW02ECfp3DoH1KcpLqNRXSFAzdNNP61jh3TJL4N59eqvfTA667YFTCh8H2AMB3Emtdit6RNf78SlpNqaduAkWe5UdyAgTkmYrsO4szIbNQPw6KsldslHbxoJe9yGv5/+VLQu22PdhxBNKbX/GNgMLaQgVsvEWWpa00IKqrXLmjp3yAbQmAd214KW0ypu2JUNpBBDaZJOzX9+kfl1TbU2C8OVZuONGN4r4frs7r1tHSbE26Buqj8f4o+Rigtdmz9ZgkVByNyT68VMXP8aSqXiTQi5OUUMqfTrVPOrnHWeXuGKD4rbg0rgtE16dFO1f+uQR4I/4/LAWJEGk4xzATY8cxVS6KWzqkx9HGP/9knZGKshbgznpZlcyJdvkJ5/R3QdNlhVtZlvnrSw0BY+4rezu3oBzJZzr937U6RAHr4sEz5q5jITvCCMVpBJlJhsUfHpnK6zJXuO1kcvQqFgeM0I0yBZo9G3oaKJsgWQAqFaC2+OnnGsifoQHhNDfQEg+lrbsy6AoGruR51GZMsmCMgMxixlNJnJm3GsjZo4A9U2Wrzj93mXq99ayE6KNPw49wJwqV2D7a7x70H7YzPxLxGcaVWcj8CU71srjDMo10nmC35utuARXHrWSRimDf1yL74GLE90a3sm0wIIVwmTEZXppnU7YmWNYUIxp9NHMoxYzL2nbZuPpW1l3afjvn/gY1PvPKRpGabUC7vObQVoe/9KfKf46ZeGsA1pwdGHcs8VTdvSrXw78yRpZqxY9tw/q5NsBWG3+B7zYD9c2ZYjTkKv0jLbrnFqQnWx0azIntg7ljb/CytQ0KrW1Oy4GJ9LZE/+3TIsavMAVSCNZzggzY/C3YE+gukKuguP5OXY+JTo9Jo8Yfmo+R5hbJMjtqDWnu1l3azdd8CafTOn6kevE6nJ6Z1dEol08EJtpCJ+JpWJoUyHvnrUs3rKEj/FdzeCOjpajlNMx40wfKiLBEjxXS+I5Lb+bS0MFKKMypsmJnZIrc6lpX4rNRP8BZDuKbrUVCGK5wnQMsOzGNJSrsb04V0lbXarXjx8TC7exZHAxtOzaHDfJul64gth8pvp8Gv8ghq3yYqAufPQ594b5rGmaJ77/UORqe38F0BO0n7uMu8O3bffZkjBBbK/Eip3fvVeAFtNiMmBolNDP8rjyIdnJeXtP/5S/yoVTjF209JFjfM4IMkpy/clxNV6lH+kP3iGRJScmK91q0Gwbqg0BBuCzNcxIA5I2VdotnSCzUqcHkyO/85/+qDO2SFaPMXCZzw7xkmU2uKL0Ok69TrxTO/Z+axZv/sFEEsJx7prtO0xFzNRIYUiqc6SZMZqi8T96/gPxCc2+rbFrzKbsXQS1F3xUCzkXUuqDhJfNfIugHqM4C5xgjKTgwdoD+BX5Ckwhfjg0/Q/tWnzu7h3n/IyxOKkcDK98XWeCPNTiworZ5AN8bgxXg08w4JaNbwTW+eoPAYDHTYE1ONgEmVwJfEb4Todm7cZopmMujlsPKncCghTTNFCALrAFVABSuux2j3FEvEhKIW7kkZ+Jch0U8tX//X0kbj3lHZ3V37ovCwihG/0oZzYT25P7Qvgt3GD4rzkcEC6W710Ibb9sW+emz3OlwZurBYrJ8/CYy93ctdeLqepj5XKOUiv7yWbLCGHKFQzXeZwW+lt8NERwxfRby/MjbOiZn60FqzwOFcNzoFPKcBuC++GXZmYvF4v3im3ESJ+hs+nNqPS5fNbS0xVzVo3uOtb0X4Dgt84e6vgOnr5qqavkyItMWNHNr58idPbVNtpM6jzhecna4u0K1UVA5/9Ox4eXgCc04Pj8GfhiLEIoXA3uFzCLHpJXkS80NkzkPoOXFk2YEuMuqvBia636nOyJdYwxcMnuhO9TJl5hTn8TnQ9Gjc/law1bzojyaZXsDw9n1jbuBE66OLcL8J3AehIjPyhOr99dvZkLjJxdZuZV2xTcr51zr4HI4tTKP3lH+BAa861puz8NCJPz30LjNrXj2UNeYVwvmfIlKfgNpRj33QqkUy5XhrMQph2p1O1j/CK/cK+x1HDvlX5HFZoDNgn0zrCAEbKRtm09WaPFaVHk9mp0CMMCUQfA3hPjRlGaz8LvzHWic6f+XmsKOSk46x/klbX9gZjq9qN4dY0JgsVv+aqG9ZNqY4CPd6+hrJeGdzjNQyBTVsQH+8QwESlEOTaigOt7AWgduJR58eAdw55Y01Y0UBdi2m0dv+xdo7jPLZOfhLQvKtQNfpO80PCHvXuyU6GpX14ZM3jJO9ky4YJr1J0Kf36rYKUoisb8pUoBqfGdNzRuMCMCVBWfVAs0eZnFFRIILkqeAEgKXrNNivK0eD41TnqLgUjnqDVVM/g1/B9hN9jmJG6MfR9P/VkkNpkgKc2Zdh+kNiQz7bsz3Dv4O31nPGKjNy+8hwzs3EGM7UPWnNn55eHmkPfdVyqxr8UZzZPer1Vft5RlJNfFpPlqSYbAChSKYEUJ/iirCTuGtH6DTgvBGc4L2QuUxss7dvp1H+az1zeqXa5K1j9GfAoqh5S/c4CM/9Q1nj6IC6k1sDFg8MTdrJvaYyEar4YKsh7LVAqKaLoDV9R4ShPMJObLEP8wsJtVxf++eezeHRbVup1urT1DIKCMunhOINvcLoyclcsyg5fQpwtu3zXPEwkcqel2WqrC1GFV1pM+gNJFbMcwtLpf/GmlDkm0XMrExfNNRL7emE7LoZa/mm+yKRfgW15M2I3i7e/2gfdDM+sd4gpzUxL2pu/ea9s2tZKcmrNwE8vuWVZIvqmrdF3ERBDSfOjgwT23d/RpbM7YIcGGT4NCtmQG5QJ1Yp1e6wzIibLYS1pZ62KE7nSN7evBD+1YFtsuZrdVSl7+DLJUpwGMgM+fDFk68ZzFoNpjlofUcUPz3EKtay90LeelewJqvmK/3KnUf9JtlyHT+MEVFfXlERE6VdFXmjVB7tGWmnU090LwP9VDsviR9j3oaqnOg7Gw0NSuSTLTc39Xx67Neo+X8GkHVmre7p58t5O6gpcUZ4c6Ktscq85serldNFsXFaDncLWhVdtfWRTg38GaHm1azYp7am1pJtwPbEsFdU7J/weR9nvWDTMrJj9Cb8Vl71awbz6AC71RxqeAgJBsqRWmGWpxtpIn801kZV/ygl902fVe2DFIatMWIjHxn+cisZO/MEnZt4XiE0ari7fAB492bHTyq/QsG4xBCWr9OP6IL9y22D8c9u5LcnP0rY3x6tOR4UXaaRxnDRzmHRB4cS+4DPoR1VdcNFLlftDPQPBvFdmzrbwPvvh9BnXRH6mV/H403reqkearXzAqh9TtHiFjEDKq4SXZzTSrISvJ8HWJVSZheQPbhUHFrbF4KCfKYdXxerVtzbCUY8Sn+TW23NXr2bW2klWDBCave9LEESxikU8mlkaP43Ckk2p1fhr7F+Ybm3qHQxZhWxiaoeXLYTNaaXyfvpJBva1cDSkDmTJ/SaOSaaMFPsVTsclWueo9NzzSP8tbdTZW5u2kZo2V/EX2wF3Ufy2Q+bAfOnjMRB8qPDqUh15T9jQYlJncck6Srz42DqUSuM44qQu4UT6MypDtduDO6MjQ966od31S9DxPeT7G9ZiJs/KRtzInws72KFGR+TnaWxBYcic4MQf6inNhXdwXfxllBvKeEAtMEA0wDMtn27/z9Dh1no257sNsw4rJ7VrmQ1avo1mFVyV7R17XF4K3kF6VZ6DKSzpvQGNG8kRb81rZi9/WVV8QLlM8d936m2DWIcXLGpf8DWFUoJDzdP0xCHHiSlaSDeXCLIptZJqQtfIkJj8xPy8HLJLfHP/I8eiGNo3zBEzm3juk7em1fRNgwpVIdWx+XW8Mf15/icj52CuKfWyEUcsZsy3qrzgTZsW0mdNdqIhibfBgGBVYW5FwJHC2uaD4q1twCktyRXP7Zq1nMHTZE7B4n3JwosNA/xJmm3ewWN+1B9izzvnEgs9I/h4pZbK21uIm9WmQdqDK3nMM3VR+8ExlLxLj4aT/tL/ev9uOhxj3mu++DoE+6U4YiytwsHBf/2d1QXA/WlR1f+HuFc/qtno9tf00wPsDJaNO/lsnFlCl4/knUkzdPNhQ+ko89l69uGh1N6NQyUfuIqd0s4hBf72BcD4WmpBvCZ1L123Vb3T3tQtnh971ypQVB3JZEc2XAo9s4A6Su1leccqmeWJNtxaBq2yKSS/X5mY0z9BI3dNRPWLm46RudX5lXKzGnq66h8oKB3bPP/iOG1Ysc3xlorMND/aSvyqYt+WCfnsUx0mwJqb2opYPyhd8qhDxQY6jKT8ERNxklnq47HiEUuxaVJ38ROsf4utzWBiJhGsGjt3/9b1NEpY2VD9wULGH+99g8FpPzWxmhWiNeJcJtw07wtqtb6EFZwo2fP0xlrItl643bh4GpPK8JQLC6EwY5kBDj9nbYMiFZUSyPMQjbXTfnFyrS9knkga0WyFGCylWVCIB1XoEaR1kUb6L6FnloPbOajzxiCpo8Bxhh1+syep6ukwnSltwQ34iGLsxMSp6T2BJdWOCP9Vlkd5HHHcjzyoPT7h7W0bvsQf12npfsykBT5Uj6RDQxOgh9sEIVvhv0z9KWM8mnh7pTnkubuvj66YFMJHWp4TOr+THKrrdfALOwYUJC4FBE3M73DQ1GXMGWauXACQ+iR6Z/Ps0Avgfne5v2TKqICiJ+T78YOKgkjm2tTgfWD8fezTWz+U+wIarPZWt8emOxpIJln7Pjq2L0DtVBxBIozUQMIvphtKrwZV4RB0RWcG5D1VGJkCJHH32VYHDDG087qMDSDftDk8G8N4nedodz0uSi8PHl/0i3bsT13xfsl+x2+W2pAwPYQYerLZq2cD/U6NEMZdrU6g6qXe+fO6sUyn7KU8OfTnzsqmA57naWDnkHQ2vtSEo3uPyzkD1pnnvuZZ52I4+0DfR37s6zzcFVRnfAGgde/GQlH4EdHxqOXslz11tjbgUOZxSWW9Bw0D6PbnukxrWqK3b4uAN/i17ymqNoudjbU+HKf71rEvFF4cCKmq2i9ChjYGyW9W5NyNYZFLtrv6o2E2SayT30W64uXRZk6fTMC3pkDF0EUVkOu6FlLLEZzY5Wcql+Lo52EZExcnRPw9wMCnEt4zd6dJpHLZm8NApJTAmcEQuj9kyqADBMFErbUM9Oo6zQNoKlL4R94eYv25nt+fDOb8wfHz4cE3hhoH5u5hQ8NXGawTZ7DbHgz1UHMTXfTURpSVlHB9UyJv+/v7Ro5joInFj0JVntdt9rkCSMkiOMct/HdCj+X8mxbZ8We/H3203yMGtqHy27ZaTDFMSylslaFZCC6dKZMZFMgetz8q3d0mp1I1QN7pnx3F5zX48v5x1oMlr8ygdE5lFoklKBMz4wZ+9I8NTlTQQWV8iOi8u8N5IEBM6Vw6uvogeXS19019t/zNZaw7Qmh9hAnNVE78vu0e0e48YMsR35etIDWc2hTOOBs3ujc1CBKZVNyg0cocrchtfjL29uvNa/LV974tvI622KH5uBTZLmqxfPLhxbOXRo1jmF/RDexCqrqvbAIY0ehnlWLuCO85uY/Y/Oa1uwsx25hp2Jd7m1kvq4U1ovcnDiTo+eHGgVTCnjC4LoP5M0DozL1qbWuG2qdztmpKKltNAG9/rV+r/i7hdSIhsxzEePCp9MkPst2th6iIHcvZ9vaAybqnaY+ZtfhmQb36Zt362FYm04mSxPdDvHQ46k2L8Gs4nSGdY82SU58fpjpf78/m2y1+iv1eA0O8v/NTeAIiQV4Q9RZ7Falp2Dx/ba2lo7dFIFzeaawjql0viGu85vPSi61muqltbA2LeHS+hsH1o8QX6Al+4dWk4g8nD1/sNBiqPKD9IsmWxSXRU92mV9ogQIuiRrK2kWxohjJNkjOop61bD0N3v/4mjHvWze6Y972S8JMwqNyfSK0R4IaDduBjsyjPgtLDI00kOvcdRXp+qtaCWJQCUTo9vC7MW6tnps/ajXVfkmeksqwaB0Wpaoup5Y8Ykz35PqnqsE+rkuTimeabHWb2aquLst6ZQ1J5iNd20yzdZKaasDoSiS/wBN3CaVBvWEHPAufKWV1ulmxlzVeDnMypFJjoimucdW57u6dD376Y9XUWFRX/mS+k8E6W9NmWgxiGJGv6MSkxxffIypVQl4LLkNS32/qQsaw6rJH8xy8GMUNAkz7fUtLmS0j2zboAYnBs9SbGY+Z8PTlh9V/T+GO7vGyED6+aXourxnDdzT5ljip53pegZd/1ShYsW2srbBXyhL160cr5fNK8yV6Lgu7hJFiAE3Y6t9hDz3xTNpWim7yoINIPTLWgkG0en3qetuzavT/zxptgu+2ayKExCBPRDctCjhh5pirR0xzZhKCmg8WqMuSC419/ncfOXaGu71D03Hx0Hfld6fv6fmhdmWtEftnYaEHRMPWGvlPT9fqZWx3fD7Auvj50j7NOrYL3X/ERoLTCzo6b1a2WwcTNYe8lsCLeJdH56Csvb0yYv7PFVT5CTI9qUTF9ZFCQln9j77r1aZ6/OL8u8m3K/9CB+w9QgiUxEC0xZh76P53/pcn3LxB+MfkPUEsDBBQAAAAIAE2Aml3LtvyFdQMAAAITAAANAAAAeGwvc3R5bGVzLnhtbN1YbW/aMBD+K1F+wJJgSMkESDQFqdI2VVo/7KshDlhz4swxHfTXzxcHAsXX9XVSFwSx73zPPec7v4hRrXeCfV8zpr1tIcp67K+1rj4HQb1cs4LWn2TFSqPJpSqoNl21CupKMZrVYFSIoBeGcVBQXvqTUbkp5oWuvaXclHrsh34wGeWy7CQD3wrMUFow746KsZ9SwReKN2NpwcXOinsgWEohlacNFTb2I5DU91Yd2R6wbHEKXkoFwsB6eMTPosXoXKjVwvANk5QkYXji5+KVkPPmOYEMnwZ5AtPrk34/egkMymxICHkQ7DFk86oNNBfikMAL3womo4pqzVQ5N53GphGeqby2fburTAZXiu6i3sB/skEtBc/A5So9Zn456A8t8+DI9JWg6dUgCdM3BjWp783itwdtS+pNQa/SyykK2rxMNSykypg61EPk70WTkWC5NuaKr9bw1rKC6pNay8I0Mk5XsqRNsewt2oaBXTIhvsNe9CM/wd7mnt1UrjPYTzyoyX3TEGqbFsZ2AP8YzWIfwV68CNar+J3UlxsTTdn0f22kZjeK5Xzb9Lf5wT+GHuHotKrEbir4qiyYjf3JDicjurfz7pjSfAlLeWm6zG6H2xyn1Oso9d6H0loqfm+8HZE6p+n9VrS6ZVvd7lNP5Uw+CmfSce7/nXMjulGG6FJz4P0v46gOfj0hlz+ZZbnmWcbK/QI7CzXpQu13ocYfL9SoC/VZWR18vFCdWQ3a3fJoSz7ZkA9SDy4bY/8bXAxFR9RbbLjQvLx2OeggzXmw7bZk4jf9/TUGvbFML8IwPLn2vPSoS64i/KhrqFg+L8Cfz2fhrD8bvh++4T9N8fPf4sOvmWZNF+aCf5JGk5aM5XQj9O1BOfa79leW8U2RHEbdQI22o7r2Fzjmo/iQI+OLlxnbsixtu4btybTbBwwearoLzbkGs7E6twZ0mB+MAWZjrTA//1M8QzQeq8O4DZ2aIWozRG2slUuTNh/Mj9smMY870iQhJI6xGU1TJ4MUm7c4hq8bDeMGFpgf8PS8ucazjVfI43WA5fSxCsEixSsRixSfa9C45w0sksSdbcwPWGBZwGoH/Lv9QE25bQiBrGLcsBWMa5IE00Atums0jpHZieHjzg+2SghJErcGdG4GhGAaWI24BmMAHDANIc3h+OA8CvbnVND96zX5A1BLAwQUAAAACABNgJpdl4q7HMAAAAATAgAACwAAAF9yZWxzLy5yZWxznZK5bsMwDEB/xdCeMAfQIYgzZfEWBPkBVqIP2BIFikWdv6/apXGQCxl5PTwS3B5pQO04pLaLqRj9EFJpWtW4AUi2JY9pzpFCrtQsHjWH0kBE22NDsFosPkAuGWa3vWQWp3OkV4hc152lPdsvT0FvgK86THFCaUhLMw7wzdJ/MvfzDDVF5UojlVsaeNPl/nbgSdGhIlgWmkXJ06IdpX8dx/aQ0+mvYyK0elvo+XFoVAqO3GMljHFitP41gskP7H4AUEsDBBQAAAAIAE2Aml15JQ9rYQEAAIkCAAAPAAAAeGwvd29ya2Jvb2sueG1sjVLLTsMwEPyVYCFxIykviarphYqHxKOCiityk02zwvZG6w0Fvp5NQkQRF07rmbVnZ0eebYlf10Svybt3IeamFmmmaRqLGryNh9RA0E5F7K0o5E0aGwZbxhpAvEuPsuws9RaDmc9GrSWnu4AECkEKSnbEM8I2/vQ7mLxhxDU6lI/c9GcHJvEY0OMnlLnJTBJr2l4T4ycFse6pYHIuN5Oh8QwsWPyhnzqTK7uOPSN2/WjVSG7OMhWskKP0N3p9qx7fQC8PqBW6RCfACytwxdQ2GDadjG6R7qzR5zDWIcQp/ydGqiosYEFF6yHIkCOD6wyGWGMTTRKsh9zctRCFbexW0hk35bCeqK+dsHiK2uCbcnA42iqhwgDlvSr9Rt/iL+8u+MMlY5CXFYoDHeOoS3KclZn5wWjhYG9/Mt0/nqU7QvNfSIfo42LJSVd6r0cnp5Nzjbt17kK5h3BLthyTHH/B/AtQSwMEFAAAAAgATYCaXSQem6KtAAAA+AEAABoAAAB4bC9fcmVscy93b3JrYm9vay54bWwucmVsc7WRPQ6DMAyFrxLlADVQqUMFTF1YKy4QBfMjEhLFrgq3L4UBkDp0YbKeLX/vyU6faBR3bqC28yRGawbKZMvs7wCkW7SKLs7jME9qF6ziWYYGvNK9ahCSKLpB2DNknu6Zopw8/kN0dd1pfDj9sjjwDzC8XeipRWQpShUa5EzCaLY2wVLiy0yWoqgyGYoqlnBaIOLJIG1pVn2wT06053kXN/dFrs3jCa7fDHB4dP4BUEsDBBQAAAAIAE2Aml3cBVLLNAEAAHsEAAATAAAAW0NvbnRlbnRfVHlwZXNdLnhtbK2Uz1KDMBDGX4Xh6pRUDx6cthf1qj34ApEsEMm/yW5b+vZuoHTGTlvr4IUAu9/3y+ZjWHzsA2DWWeNwmTdE4UkILBuwEgsfwHGl8tFK4sdYiyDLVtYgHubzR1F6R+BoRskjXy1eoJIbQ9lrx69Re7fMIxjMs+ehMbGWuQzB6FIS18XWqRPK7EAoWNn3YKMD3nFDLs4SUuUy4LLuK0B9ItQ2jdYXWPO+hRi1gmwtI71Jyw2iMwJpbwCL69gzc/mq0iUoX24sSwoMEaTCBoCsKQbTccoLZOJUYLjeT+b3NteA3LmOPiCnHOHvuDHGpJ4FNoJI+vqIRyJbT54PUtIK1I1sPt6dj22fB4p+mX7GPzM++v+yDxXlTrsax5vp+zgY3TD/p/ftf3/aaS2s1G7ki/6fs/oGUEsBAhQDFAAAAAgATYCaXUbHTUiVAAAAzQAAABAAAAAAAAAAAAAAAIABAAAAAGRvY1Byb3BzL2FwcC54bWxQSwECFAMUAAAACABNgJpdRETlAPkAAAArAgAAEQAAAAAAAAAAAAAAgAHDAAAAZG9jUHJvcHMvY29yZS54bWxQSwECFAMUAAAACABNgJpdmVycIxAGAACcJwAAEwAAAAAAAAAAAAAAgAHrAQAAeGwvdGhlbWUvdGhlbWUxLnhtbFBLAQIUAxQAAAAIAE2Aml1QOuzoaAcAADwfAAAYAAAAAAAAAAAAAACAgSwIAAB4bC93b3Jrc2hlZXRzL3NoZWV0MS54bWxQSwECFAMUAAAACABNgJpdbO5yV1gBAAA9AwAAGAAAAAAAAAAAAAAAgAHKDwAAeGwvZHJhd2luZ3MvZHJhd2luZzEueG1sUEsBAhQDFAAAAAgATYCaXahD7GeOAAAA7QAAACMAAAAAAAAAAAAAAIABWBEAAHhsL2RyYXdpbmdzL19yZWxzL2RyYXdpbmcxLnhtbC5yZWxzUEsBAhQDFAAAAAgATYCaXXf3IoWNAAAA8wAAACMAAAAAAAAAAAAAAIABJxIAAHhsL3dvcmtzaGVldHMvX3JlbHMvc2hlZXQxLnhtbC5yZWxzUEsBAhQDFAAAAAgATYCaXVUByNf5FAAAgRUAABQAAAAAAAAAAAAAAIAB9RIAAHhsL21lZGlhL2ltYWdlMS5qcGVnUEsBAhQDFAAAAAgATYCaXcu2/IV1AwAAAhMAAA0AAAAAAAAAAAAAAIABICgAAHhsL3N0eWxlcy54bWxQSwECFAMUAAAACABNgJpdl4q7HMAAAAATAgAACwAAAAAAAAAAAAAAgAHAKwAAX3JlbHMvLnJlbHNQSwECFAMUAAAACABNgJpdeSUPa2EBAACJAgAADwAAAAAAAAAAAAAAgAGpLAAAeGwvd29ya2Jvb2sueG1sUEsBAhQDFAAAAAgATYCaXSQem6KtAAAA+AEAABoAAAAAAAAAAAAAAIABNy4AAHhsL19yZWxzL3dvcmtib29rLnhtbC5yZWxzUEsBAhQDFAAAAAgATYCaXdwFUss0AQAAewQAABMAAAAAAAAAAAAAAIABHC8AAFtDb250ZW50X1R5cGVzXS54bWxQSwUGAAAAAA0ADQBoAwAAgTAAAAAA"


def asc_samples_workbook(day):
    from io import BytesIO
    from zipfile import ZIP_DEFLATED, ZipFile
    with connect(SAMPLES_DB) as db:
        records=db.execute("SELECT json_remove(metadata,'$.foto_extension','$.foto_aire','$.foto_temperatura'),elemento,remision,sample_time,slump,username FROM samples WHERE sample_date=? AND deleted_at IS NULL ORDER BY sample_time,id",(day,)).fetchall()
    rows=[]
    for raw,element,rem,hour,reading,username in records:
        m=json.loads(raw)
        if concrete_record_type(m)!="Asentamiento y muestra":
            continue
        r=4+len(rows)
        style=4 if r%2==0 else 6
        cells=[]
        def cell(col,v,numeric=False):
            text=str(v or "")
            if numeric and fullmatch(r"[0-9]+(?:[.,][0-9]+)?",text):
                cells.append(f'<c r="{col}{r}" s="{style}"><v>{text.replace(",",".")}</v></c>')
            else:
                cells.append(f'<c r="{col}{r}" s="{style}" t="inlineStr"><is><t>{escape(text)}</t></is></c>')
        def percent(col,formula,rate):
            cache=f'<v>{rate/100}</v>' if rate is not None else ''
            cells.append(f'<c r="{col}{r}" s="5"><f>{escape(formula)}</f>{cache}</c>')
        for c,k in zip("ABCDEF",("cliente_muestra","obra","mezcla","volumen","cementante_kg_m3","fc_mpa")):
            cell(c,m.get(k),c in "DEF")
        for c,v in zip("GHIJK",(" · ".join(dict.fromkeys(filter(None,(rem,m.get("codigo_muestra"))))),display_co(m.get("hora_muestreo") or hour),element_identification(element,m),measured_label(reading,m),username)):
            cell(c,v)
        for age,cols in zip(SAMPLE_AGES,("LMNO","PQRS","TUVW")):
            for c,k in zip(cols,sample_keys(age)):
                cell(c,m.get(k),True)
            group=f"{cols[0]}{r}:{cols[2]}{r}"
            percent(cols[3],f'IF(AND(COUNT({group})=3,MIN({group})>0,ISNUMBER(F{r}),F{r}>0),ROUND(AVERAGE({group})*100/F{r},0)/100,"")',sample_percent(m,age))
        refs=f"O{r},S{r},W{r}"
        percent("X",f'IF(AND(COUNT(Y{r}:AA{r})=3,MIN(Y{r}:AA{r})>0,F{r}>0),ROUND(AVERAGE(Y{r}:AA{r})*100/F{r},0)/100,IF(ISNUMBER(W{r}),W{r},""))',sample_total(m))
        for c,k in zip(("Y","Z","AA"),WITNESSES):
            cell(c,m.get(k) if needs_witnesses(m) else "",True)
        rows.append(f'<row r="{r}" ht="42" customHeight="1">{"".join(cells)}</row>')
    out=BytesIO()
    with ZipFile(BytesIO(b64decode(ASC_TEMPLATE_XLSX))) as src, ZipFile(out,"w",ZIP_DEFLATED,compresslevel=9) as dst:
        for name in src.namelist():
            data=src.read(name)
            if name=="xl/worksheets/sheet1.xml":
                xml=data.decode()
                xml=xml[:xml.index('<row r="4"')]+''.join(rows)+xml[xml.index('</sheetData>'):]
                data=xml.replace('FECHA_OBRA',escape(display_co(day))).replace('A1:AA5',f'A1:AA{3+len(rows)}').encode()
            if name.endswith(".xml"):
                data=data
            dst.writestr(name,data)
    return out.getvalue()



# Registro de humedad: formato suministrado (company logo updated; unrelated certification removed).
ASC19_TEMPLATE_XLSX = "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"


def asc19_workbook(day="", identifier=None):
    """Build a fresh register from the saved records, preserving each printed form."""
    from io import BytesIO
    from zipfile import ZipFile, ZIP_DEFLATED
    from re import sub, subn, search
    from xml.sax.saxutils import escape as xml_escape
    from textwrap import wrap

    with connect(SAMPLES_DB) as db:
        if identifier is not None:
            records = db.execute("""SELECT sample_date,sample_time,remision,slump,username,json_remove(metadata,'$.foto_extension','$.foto_aire','$.foto_temperatura')
                FROM samples WHERE id=? AND deleted_at IS NULL""", (identifier,)).fetchall()
            if not records:
                return None
            day = records[0][0]
        else:
            records = db.execute("""SELECT sample_date,sample_time,remision,slump,username,json_remove(metadata,'$.foto_extension','$.foto_aire','$.foto_temperatura')
                FROM samples WHERE sample_date=? AND deleted_at IS NULL ORDER BY sample_time,id""", (day,)).fetchall()
    pages, page_rows, adjustments = [], [], 0
    for _, hour, rem, reading, user, raw in records:
        meta = json.loads(raw)
        classification = concrete_comparison(reading, meta)
        is_adjustment = classification == "Fuera del intervalo" or meta.get("asc19_visual") == "no_conforme" or bool(meta.get("correcciones_realizadas"))
        if len(page_rows) == 15 or (is_adjustment and adjustments == 4):
            pages.append(page_rows)
            page_rows, adjustments = [], 0
        page_rows.append((hour, rem, reading, user, meta, classification, is_adjustment))
        adjustments += int(is_adjustment)
    if page_rows or not pages:
        pages.append(page_rows)

    def name(user):
        return "Cristhian Fernando Reyes Florez" if user == ADMIN_USERNAME else user or ""

    def cell(xml, address, value):
        # Keep the original cell styles, merges, borders, and print formatting.
        # Inline strings ensure user text is never interpreted as an Excel formula.
        pattern = r'<c r="' + address + r'"([^>]*?)(?:/>|>.*?</c>)'
        def replace(match):
            attrs = sub(r'\s+t="[^"]*"', '', match[1])
            value_clean = sub(r'[\x00-\x08\x0b\x0c\x0e-\x1f]', '', str(value or ""))
            return '<c r="' + address + '"' + attrs + ' t="inlineStr"><is><t xml:space="preserve">' + xml_escape(value_clean) + '</t></is></c>'
        result, count = subn(pattern, replace, xml, count=1, flags=__import__("re").S)
        if count != 1:
            raise ValueError(": falta la celda " + address)
        return result

    def increase_height(xml, row, height):
        return sub(r'(<row r="'+str(row)+r'"[^>]*?\bht=")([^"]+)(")', lambda x:x[1]+str(max(float(x[2]),height))+x[3], xml,count=1)

    def render_sheet(source, batch, index):
        xml = cell(source, "K1", display_co(day))
        xml = cell(xml, "D10", "INSPECCIÓN\nVISUAL")
        xml = cell(xml, "F10", "RESULTADO ENSAYO REALIZADO\n(″ o cm)")
        if index > 1:
            xml = xml.replace(' tabSelected="1"', '')
        xml = sub(r'<selection activeCell="[^"]+" sqref="[^"]+"', '<selection activeCell="A1" sqref="A1"', xml, count=1)
        adjust = 0
        for pos, (hour, rem, reading, user, m, classification, is_adjustment) in enumerate(batch):
            r = 12 + 2*pos
            visual = m.get("asc19_visual")
            measured = measured_label(reading, m)
            compare = {"Dentro del intervalo":"Dentro", "Fuera del intervalo":"Fuera", "Sin criterio comparable":"Sin criterio"}.get(classification,"")
            fields = {"A":rem, "B":m.get("mezcla"), "C":hour, "D":"X" if visual=="conforme" else "",
                      "E":"X" if visual=="no_conforme" else "", "F":measured+"\n"+compare,
                      "G":name(user), "H":name(m.get("asc19_reviewer"))}
            for col, value in fields.items():
                if value:
                    xml = cell(xml,col+str(r),value)
            if not is_adjustment:
                continue
            ar = 10 + 8*adjust
            adjust += 1
            actions = [CORRECTION_ACTIONS[a] for a in m.get("correcciones_realizadas",[]) if a in CORRECTION_ACTIONS]
            support = m.get("soporte_correccion") or ""
            bache = m.get("asc19_lote") or m.get("lote") or ""
            volume = m.get("asc19_volumen") or m.get("volumen") or ""
            work = m.get("asc19_obra") or m.get("obra") or ""
            post = m.get("asc19_resultado_ajuste") or ""
            vals = {"I"+str(ar):"Remisión: "+rem,
                    "K"+str(ar):"Bache: "+bache,
                    "M"+str(ar):"m³: "+volume,
                    "N"+str(ar):"Obra: "+work,
                    "K"+str(ar+1):measured+"; "+classification,
                    "O"+str(ar+5):measured_value_text(post,measurement_settings(m)[1]) if post else "",
                    "O"+str(ar+6):"Sí" if concrete_record_type(m)=="Asentamiento y muestra" else "No",
                    "J"+str(ar+7):"Realizó: "+name(m.get("correcciones_usuario")) if actions else "Realizó: ",
                    "M"+str(ar+7):"Revisó: "+name(m.get("asc19_reviewer"))}
            detail = " ".join(actions) if actions else "Sin corrección ejecutada registrada."
            if support:
                detail += " Soporte: "+support
            lines = wrap(detail, width=76, replace_whitespace=True, drop_whitespace=True) or [""]
            # Distribute all text over the three original lines; for unusually long
            # observations expand the affected row rather than silently truncating.
            group_size = max(1, (len(lines)+2)//3)
            for j in range(3):
                chunk = lines[j*group_size:(j+1)*group_size]
                vals["J"+str(ar+2+j)] = "\n".join(chunk)
                if len(chunk)>2:
                    xml = increase_height(xml,ar+2+j,14*len(chunk)+4)
            for address, value in vals.items():
                xml = cell(xml,address,value)
        return xml.encode("utf-8")

    out = BytesIO()
    with ZipFile(BytesIO(b64decode(ASC19_TEMPLATE_XLSX))) as src, ZipFile(out,"w",ZIP_DEFLATED,compresslevel=9) as dst:
        sheet_source = src.read("xl/worksheets/sheet1.xml").decode("utf-8")
        sheet_names = [f"Registro-asentamientos-{i}" for i in range(1,len(pages)+1)]
        for item in src.namelist():
            data = src.read(item)
            if item == "xl/worksheets/sheet1.xml":
                data = render_sheet(sheet_source,pages[0],1)
            elif item == "xl/workbook.xml":
                xml=data.decode()
                sheets = ''.join(f'<sheet name="{n}" sheetId="{i}" r:id="rId{1 if i==1 else i+3}"/>' for i,n in enumerate(sheet_names,1))
                areas = ''.join(f'<definedName name="_xlnm.Print_Area" localSheetId="{i}">\'{n}\'!$A$1:$S$42</definedName>' for i,n in enumerate(sheet_names))
                xml=sub(r'<sheets>.*?</sheets>',lambda _: '<sheets>'+sheets+'</sheets>',xml,count=1)
                xml=sub(r'<definedNames>.*?</definedNames>',lambda _: '<definedNames>'+areas+'</definedNames>',xml,count=1)
                data=xml.encode()
            elif item == "xl/_rels/workbook.xml.rels":
                extra=''.join(f'<Relationship Id="rId{i+3}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{i}.xml"/>' for i in range(2,len(pages)+1))
                data=data.replace(b'</Relationships>',extra.encode()+b'</Relationships>')
            elif item == "[Content_Types].xml":
                extra=''.join(f'<Override PartName="/xl/worksheets/sheet{i}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/><Override PartName="/xl/drawings/drawing{i}.xml" ContentType="application/vnd.openxmlformats-officedocument.drawing+xml"/>' for i in range(2,len(pages)+1))
                data=data.replace(b'</Types>',extra.encode()+b'</Types>')
            elif item == "xl/sharedStrings.xml":
                data=sub(rb' count="\d+"',b'',data,count=1)
            if item.endswith(".xml"):
                data=data
            dst.writestr(item,data)
        for i,batch in enumerate(pages[1:],2):
            dst.writestr(f"xl/worksheets/sheet{i}.xml",render_sheet(sheet_source,batch,i))
            rels=src.read("xl/worksheets/_rels/sheet1.xml.rels").replace(b"../drawings/drawing1.xml",f"../drawings/drawing{i}.xml".encode())
            dst.writestr(f"xl/worksheets/_rels/sheet{i}.xml.rels",rels)
            dst.writestr(f"xl/drawings/drawing{i}.xml",src.read("xl/drawings/drawing1.xml"))
            dst.writestr(f"xl/drawings/_rels/drawing{i}.xml.rels",src.read("xl/drawings/_rels/drawing1.xml.rels"))
    return out.getvalue()


ALBUM_PATH = "/concreto/fundidas/fotos"
ALBUM_ROOT = "Registro fotográfico fundidas"
ALBUM_TYPE = "COALESCE(NULLIF(json_extract(metadata,'$.tipo_concreto'),''),'sin_tipo')"


def album_name(day,kind):
    label=CONCRETE_TYPES.get(kind,("Sin tipo registrado",))[0]
    return f"Fundida {date.fromisoformat(day):%d-%m-%Y} - {label}"


ALBUM_PAGE_SIZE = 20


def album_rows(db,day="",kind="",limit=None,offset=0):
    filters=["deleted_at IS NULL"]
    args=[]
    if day:
        filters.append("sample_date=?")
        args.append(day)
    if kind:
        filters.append(ALBUM_TYPE+"=?")
        args.append(kind)
    query=f"""SELECT id,sample_date,sample_time,remision,elemento,photo,metadata,{ALBUM_TYPE}
              FROM samples WHERE {' AND '.join(filters)} ORDER BY sample_date DESC,time(sample_time),id"""
    if limit is not None:
        query += " LIMIT ? OFFSET ?"
        args.extend((limit,offset))
    for i,d,hour,rem,element,photo,raw,t in db.execute(query,args):
        meta=json.loads(raw)
        pictures=[(key,label,source) for key,label,source in sample_photos(photo,meta) if source]
        yield i,d,hour,rem,element_identification(element,meta),t,pictures


def album_export(output,day="",kind=""):
    from re import sub
    from zipfile import ZipFile
    with connect(SAMPLES_DB) as db, ZipFile(output,"w",allowZip64=True) as archive:
        archive.writestr(ALBUM_ROOT+"/",b"")
        for i,d,hour,rem,element,t,pictures in album_rows(db,day,kind):
            folder=sub(r'[^\w .()-]',"-",album_name(d,t))
            code=sub(r'[^A-Za-z0-9_-]',"-",rem or "Registro")[:45]
            base=f"{ALBUM_ROOT}/{folder}/{code} - {hour.replace(':','h')} - {i:05d}/"
            archive.writestr(base,b"")
            for n,(key,label,source) in enumerate(pictures,1):
                image=pdf_jpeg(source)
                if image:
                    archive.writestr(f"{base}{n:02d} - {label}.jpg",image[0])


def album_page(day="",kind="",page_number=1):
    params=urlencode(dict(fecha=day,tipo=kind))
    heading=album_name(day,kind) if kind else (f"Fundidas del {date.fromisoformat(day):%d-%m-%Y}" if day else ALBUM_ROOT)
    back=ALBUM_PATH if day else "/concreto"
    result=[]
    pagination=""
    with connect(SAMPLES_DB) as db:
        if not kind:
            counts=db.execute(f"""SELECT sample_date,{ALBUM_TYPE},COUNT(*) FROM samples
                WHERE deleted_at IS NULL AND (?='' OR sample_date=?)
                GROUP BY 1,2 ORDER BY 1 DESC,2""",(day,day))
            for d,t,n in counts:
                link=ALBUM_PATH+"?"+urlencode(dict(fecha=d,tipo=t))
                result.append(f"""<a class="album-folder" href="{escape(link,quote=True)}">
                <svg viewBox="0 0 48 38" width="50" aria-hidden="true"><path fill="#ba4e04" d="M1 34V5Q1 1 5 1H19L25 7H42Q46 7 46 11V34Z"/>
                <path fill="#ffac43" d="M1 12H47L44 36H4Z"/></svg>
                <span><b>{escape(album_name(d,t))}</b><br>{n} {'prueba' if n==1 else 'pruebas'} · Abrir carpeta</span></a>""")
        else:
            offset=(page_number-1)*ALBUM_PAGE_SIZE
            records=list(album_rows(db,day,kind,ALBUM_PAGE_SIZE+1,offset))
            more=len(records)>ALBUM_PAGE_SIZE
            records=records[:ALBUM_PAGE_SIZE]
            def page_link(n,label):
                href=ALBUM_PATH+"?"+urlencode(dict(fecha=day,tipo=kind,pagina=n))
                return f'<a class="back" href="{escape(href,quote=True)}">{label}</a>'
            previous=page_link(page_number-1,"← Anterior") if page_number>1 else ""
            following=page_link(page_number+1,"Siguiente →") if more else ""
            if previous or following:
                shown=f" · Pruebas {offset+1}–{offset+len(records)}" if records else ""
                pagination=f'<nav class="report-actions" aria-label="Páginas de fotografías">{previous}<span>Página {page_number}{shown}</span>{following}</nav>'
            for i,d,hour,rem,element,t,pictures in records:
                tiles=[]
                for key,label,source in pictures:
                    path=evidence_path(i,key,source)
                    tiles.append(f'<a href="{path}" target="_blank" rel="noopener"><img loading="lazy" decoding="async" data-src="{path}" alt="{escape(label)}">{escape(label)}</a>')
                result.append(f"""<details class="album-test" {'open' if not result else ''}>
                <summary>{escape(rem or f'Prueba {i}')} · {escape(hour)} · {len(tiles)} fotos
                <br><small>{escape(element)}</small></summary>
                <div class="album-tiles">{''.join(tiles) or '<p>Prueba sin fotografías.</p>'}</div>
                <a href="/concreto/editar/{i}">Editar fotografías de la prueba</a></details>""")
    download=f'<a class="back" href="{ALBUM_PATH}.zip?{escape(params)}">Descargar {"carpeta" if kind else "día" if day else "todo"} en ZIP</a>' if result else ""
    return f"""
    <style>
    .album-folder,.album-test{{display:flex;gap:1rem;align-items:center;padding:1rem;border:1px solid #f1cda7;border-radius:16px;background:#fffaf4;margin:.75rem 0;overflow-wrap:anywhere}}
    .album-folder:hover{{background:#fff0da}}.album-folder svg{{flex:none}}
    .album-test{{display:block}}.album-test summary{{color:#873503;cursor:pointer;font-weight:bold}}
    .album-tiles{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(195px,100%),1fr));gap:1rem;margin:1rem 0}}
    .album-tiles img{{display:block;width:100%;height:225px;object-fit:contain;background:white;border-radius:10px;margin-bottom:.5rem}}
    </style>
    <a class="back" href="{back}">Volver a {'todas las fundidas' if day else 'Concreto'}</a>
    <section class="module"><h2>{escape(heading)}</h2>
    <form action="{ALBUM_PATH}" class="report-actions"><label>Fecha de fundida<input name="fecha" type="date" value="{day}"></label>
    <button>Buscar</button>{download}</form>
    {pagination}{''.join(result) or '<p>No hay pruebas registradas para esta consulta.</p>'}{pagination}</section><script>
    for(const card of document.querySelectorAll('.album-test')){{
      const load=()=>{{if(card.open)for(const img of card.querySelectorAll('img[data-src]')){{img.src=img.dataset.src;img.removeAttribute('data-src');}}}};
      card.addEventListener('toggle',load);load();
    }}</script>"""


CONCRETE_ART = {
    "humedad": '<path d="M22 119L66 62L119 119Z" fill="#f7ac46"/><path d="M88 120L120 78L153 92L182 120Z" fill="#687987"/><path d="M175 10Q101 109 175 114Q249 109 175 10" fill="#218fb9"/><path d="M154 81Q156 95 170 96" fill="none" stroke="white" stroke-width="7" stroke-linecap="round"/><path d="M20 121H233" stroke="#764619" stroke-width="5"/>',
    "fotos": """<path d="M49 110V32Q49 23 58 23H110L125 37H203Q211 37 211 47V112Z" fill="#ae4500"/>
    <rect x="69" y="44" width="124" height="56" rx="6" fill="white"/>
    <path d="M42 55H220L210 124H53Z" fill="#ff9729"/>
    <g class="service-detail"><path fill="#273c50" d="M95 75H115L120 67H143L149 75H166V113H95Z"/>
    <circle cx="131" cy="93" r="15" fill="white"/><circle cx="131" cy="93" r="10" fill="#486e85"/><circle cx="135" cy="89" r="3" fill="white"/></g>""",
    "reclamo": """<rect x="71" y="14" width="96" height="120" rx="10" fill="#24384b"/><rect x="77" y="20" width="84" height="108" rx="6" fill="#fff"/><path d="M90 42h55M90 55h38M90 68h29" stroke="#b6bdc4" stroke-width="5"/><g class="service-detail"><circle cx="153" cy="84" r="33" fill="#fff1de" stroke="#ee6800" stroke-width="8"/><path d="M178 109l23 22" stroke="#26384a" stroke-width="12" stroke-linecap="round"/><path d="M135 96l12-16 10 6 13-19" fill="none" stroke="#d64900" stroke-width="5"/></g>""",
    "registros": """
    <path fill="#53616d" d="M22 106l101-27 118 26-103 31-116-24z"/>
    <path fill="#a8b3bb" d="M22 106l101-29 118 28-103 27z"/>
    <path fill="#dfe5e7" d="M35 105l88-24 104 24-89 23z"/>
    <g stroke="#713316" stroke-width="2" stroke-linejoin="round">
      <path fill="#e86a17" d="M68 29h36l20 77q-36 15-76 0z"/>
      <path fill="#ff9938" stroke="none" d="M70 30h14l-6 81-24-5z"/>
      <path fill="#ac440b" stroke="none" d="M96 33l7-2 19 74-17 5z"/>
      <ellipse cx="86" cy="29" rx="19" ry="6" fill="#ffb461"/>
      <ellipse cx="86" cy="29" rx="14" ry="3.5" fill="#56301d" stroke="none"/>
      <path fill="none" stroke-width="4" d="M60 62H49v16h7m57-16h10v16h-6"/>
      <path d="M46 103l-11 3 11 5 10-3m65-5 12 3-8 6-8-3" fill="#f68825"/>
    </g>
    <path fill="#77828a" d="M139 103l10-21 9-6 7-10 13-4 14 5 7 13 9 5 8 19q-36 14-77-1"/>
    <path fill="#b3bdc1" d="M139 103l10-21 9-6 7-10 13-4 14 5-17 8-11 22z"/>
    <path stroke="#505b62" stroke-width="4" stroke-linecap="round" d="M174 87h1m12-10h1m-26 18h1m32 1h1"/>
    <g class="service-detail">
      <path stroke="#394b56" stroke-width="5" stroke-linecap="round" d="M53 24h168"/>
      <path fill="#ffc354" stroke="#774415" d="M204 27h13v77h-13z"/>
      <path stroke="#55341a" stroke-width="2" d="M204 35h7m-7 8h4m-4 8h7m-7 8h4m-4 8h7m-7 8h4m-4 8h7m-7 8h4"/>
      <path stroke="#cb4710" stroke-width="2" d="M179 29v30m-4-25 4-5 4 5m0 20-4 5-4-5" fill="none"/>
    </g>""",
    "disenos": """
    <g transform="rotate(-8 108 72)">
      <rect x="53" y="15" width="108" height="119" rx="9" fill="#374753"/>
      <rect x="60" y="23" width="94" height="103" rx="4" fill="white"/>
      <rect x="86" y="10" width="42" height="19" rx="5" fill="#ff8526"/>
      <circle cx="107" cy="17" r="3" fill="#fff3df"/>
      <circle cx="91" cy="56" r="15" stroke="#ffae56" stroke-width="9" fill="none"/>
      <path d="M91 41a15 15 0 0 1 13 22" stroke="#d9550c" stroke-width="9" fill="none"/>
      <path d="M118 45h23m-23 10h17m-17 10h20M73 87h66m-66 12h66m-66 12h47" stroke="#a2afb7" stroke-width="4" stroke-linecap="round"/>
    </g>
    <g class="service-detail">
      <path d="M173 22v26l-36 60q-8 16 9 16h74q16 0 8-16l-35-60V22" fill="#fff" stroke="#354957" stroke-width="4"/>
      <rect x="166" y="15" width="34" height="10" rx="4" fill="#536979"/>
      <path d="M145 110l17-29q10-7 22-2t19-1l19 32q3 7-5 7h-67q-9 0-5-7" fill="#ff8322"/>
      <path d="M192 58h7m-7 11h13m-13 12h19m-19 12h12" stroke="#374753" stroke-width="3"/>
      <g fill="#ffdda3"><circle cx="169" cy="100" r="6"/><circle cx="180" cy="89" r="3"/><circle cx="187" cy="108" r="4"/></g>
    </g>""",
    "resistencias": """
    <path d="M46 19v87h179M46 43h179M46 72h179M90 19v87m45-87v87m45-87v87m45-87v87" stroke="#ebc99e" fill="none"/>
    <g class="service-detail" fill="white" stroke="#e2620b" stroke-width="5" stroke-linejoin="round" stroke-linecap="round">
      <path d="M48 90l42-30 45-24 45-10 45-6m-11-7 11 7-8 11" fill="none"/>
      <circle cx="90" cy="60" r="5"/><circle cx="135" cy="36" r="5"/><circle cx="180" cy="26" r="5"/>
    </g>
    """ + "".join(f"""
    <g transform="translate({x} {y})">
      <path d="M-23 0v{h}a23 8 0 0 0 46 0V0" fill="#647582"/>
      <path d="M-21 0v{h}q2 5 22 7V0" fill="#9fadb5"/>
      <ellipse rx="23" ry="8" fill="#d9e0e4" stroke="#586874" stroke-width="1.5"/>
      <path d="M-23 15q23 15 46 0v9q-23 15-46 0z" fill="#ff8422"/>
      <path d="M-13 0l6-2m8 4h5m5-4h3" stroke="#8d9ba5" stroke-width="2"/>
    </g>""" for x, y, h in ((83,91,31),(187,57,65),(135,73,52))),
}


def concrete_art(service):
    return f"""<svg class="service-art" aria-hidden="true" viewBox="0 0 264 148">
    <circle cx="132" cy="74" r="66" fill="#ffdfb5"/>
    <ellipse cx="132" cy="129" rx="105" ry="9" fill="#a9460e" opacity=".13"/>
    {CONCRETE_ART[service]}</svg>"""


MOISTURE = "/concreto/humedad"


def moisture_result(wh, ws):
    from decimal import ROUND_HALF_UP
    if not wh and not ws:
        return ""
    if not all(fullmatch(r"[0-9]{1,9}(?:[.,][0-9]{1,4})?", x) for x in (wh, ws)):
        raise ValueError("Completa ambos pesos con números de hasta cuatro decimales.")
    wet, dry = (Decimal(x.replace(",", ".")) for x in (wh, ws))
    if dry <= 0:
        raise ValueError("El peso seco debe ser mayor que cero.")
    if wet < dry:
        raise ValueError("El peso húmedo debe ser igual o mayor que el peso seco.")
    result = ((wet-dry)*100/dry).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)
    return str(result).replace(".",",")+" %"


AGGREGATES = ("Arena","Grava")


def moisture_slots(fields):
    # Preserve historical slot indices when opening older records.
    last=max([3]+[int(k[4:]) for k in fields if fullmatch(r"hora[1-9][0-9]{0,3}",k)])
    return range(1,min(last,1440)+1)


def moisture_take(values,i):
    keys=[f"hora{i}"]+[f"{key}{i}{m}" for m in AGGREGATES for key in ("wh","ws","temp","proveedor","hallazgo","firma")]
    return tuple(values.get(k,"") for k in keys)


def save_moisture(form, user):
    day = local_timestamp()[:10]
    data = {}
    hours = set()
    current_hour = local_timestamp()[11:16]
    for i in moisture_slots(form):
        for material in AGGREGATES:
            wet,dry = (work_field(form,f"{prefix}{i}{material}",16,False) for prefix in ("wh","ws"))
            try:
                result = moisture_result(wet,dry)
            except ValueError as exc:
                raise ValueError(f"Toma {i} · {material}. {exc}") from exc
            extra={key:work_field(form,f"{key}{i}{material}",limit,False)
                   for key,limit in (("proveedor",45),("temp",8),("hallazgo",90),("firma",42))}
            if extra["temp"] and not fullmatch(r"-?[0-9]{1,3}(?:[.,][0-9]{1,2})?",extra["temp"]):
                raise ValueError(f"Toma {i} · {material}. Revisa la temperatura en °C.")
            if any(extra.values()) and not result:
                raise ValueError(f"Toma {i} · {material}. Completa las dos masas.")
            if result:
                data.update({f"{k}{i}{material}":v for k,v in extra.items() if v})
                data[f"wh{i}{material}"]=wet
                data[f"ws{i}{material}"]=dry
        if any(f"wh{i}{m}" in data for m in AGGREGATES):
            data[f"hora{i}"]=current_hour
            hours.add(current_hour)
    for key in ("elaboro","reviso"):
        name=work_field(form,key,60,False)
        if name:
            data[key]=name
    if not hours:
        raise ValueError("Registra al menos una hora y los pesos de un agregado.")
    with connect(SAMPLES_DB) as db:
        db.execute("BEGIN IMMEDIATE")
        row=db.execute("SELECT revision, readings FROM aggregate_moisture WHERE day=?",(day,)).fetchone()
        version=row[0] if row else 0
        if str(version)!=work_field(form,"revision",12):
            raise ValueError("La jornada cambió. Recarga la fecha para consultar la última versión antes de guardar.")
        if row and any(k.startswith(("wh","ws","hora")) and k not in data for k in json.loads(row[1])):
            raise ValueError("No dejes en blanco mediciones ya guardadas. Corrige los pesos en sus campos.")
        previous=json.loads(row[1]) if row else {}
        old_slots={i for i in moisture_slots(previous) if previous.get(f"hora{i}")}
        current_slots={i for i in moisture_slots(data) if data.get(f"hora{i}")}
        if any(i>5 for i in current_slots-old_slots) or len(current_slots)>max(5,len(old_slots)):
            raise ValueError("Máximo 10 registros diarios en 5 tomas de arena y grava.")
        for i in moisture_slots(form):
            key=f"aval{i}"
            if form.get(key):
                if user!=ADMIN_USERNAME or form[key]!=["1"]:
                    raise ValueError("Solo el administrador puede firmar como ingeniero.")
                if not data.get(f"hora{i}"):
                    raise ValueError(f"Completa los datos de la toma {i} antes de firmarla.")
                image=admin_report_signature(user)
                if not image:
                    raise ValueError("No hay firma del ingeniero configurada.")
                data[key]=dict(user=user,stamp=local_timestamp(),image=sha256(image.encode()).hexdigest())
            elif previous.get(key) and moisture_take(previous,i)==moisture_take(data,i):
                data[key]=previous[key]
        db.execute("INSERT OR REPLACE INTO aggregate_moisture VALUES(?,?,?,?,?)",
                   (day,version+1,json.dumps(data),user,local_timestamp()))
    return day


def moisture_pdf(day):
    with connect(SAMPLES_DB) as db:
        record=db.execute("SELECT readings FROM aggregate_moisture WHERE day=?",(day,)).fetchone()
    data=json.loads(record[0]) if record else {}
    image=admin_report_signature(ADMIN_USERNAME)
    fingerprint=sha256(image.encode()).hexdigest() if image else ""
    pages,photos=[],{}
    measured={i:[m for m in AGGREGATES if data.get(f"wh{i}{m}") and data.get(f"ws{i}{m}")]
              for i in moisture_slots(data) if data.get(f"hora{i}")}
    groups=[i for i in measured if measured[i]]
    full=sum(map(len,measured.values()))>10
    capacity=6
    for offset in range(0,max(1,len(groups)),capacity):
        takes=groups[offset:offset+capacity]
        cmds=[b"q 1 0 0 1 0 396 cm 0.55 w 0 0 0 RG" if full else b"q 0.55 w 0 0 0 RG"]
        pages.append(cmds)
        def box(x,y,w,h,gray=False):
            cmds.append(f"{'0.81 g ' if gray else ''}{x} {396-y-h} {w} {h} re {'B' if gray else 'S'}".encode())
        def label(x,y,w,h,text,size=6,bold=False,left=False):
            if not text:return
            text=display_co(str(text))
            while True:
                lines=[v for line in text.splitlines() for v in wrap(line,max(1,int((w-3)/(.57*size))))]
                if len(lines)*size*1.14<=h-1 or size<3:break
                size-=.25
            for j,line in enumerate(lines):
                units=sum(.28 if c in " il.,:|!" else .9 if c in "WmM%" else .68 if c.isupper() else .55 for c in line)
                fs=min(size,(w-3)/max(units,.1))
                xx=x+3 if left else x+(w-units*fs)/2
                yy=396-y-h/2+(len(lines)-1-2*j)*size*.57-fs*.34
                cmds.append(pdf_text(round(xx,2),round(yy,2),line,round(fs,2),"F2" if bold else "F1","0 0 0"))
        for x,w in [(12,88),(100,417),(517,83)]:box(x,34,w,70)
        cmds.append(b"q 58 0 0 58 27 298 cm /CRLogo Do Q" if REPORT_CTR.get() else b"q 72 0 0 21.87 20 316 cm /CRLogo Do Q")
        label(101,35,415,37,"SISTEMA DE GESTIÓN DE LA CALIDAD\nASEGURAMIENTO DE CALIDAD\nREGISTRO DE DATOS DE HUMEDAD EN AGREGADOS\nAÑO DE VIGENCIA: 2027",7,True,True)
        label(101,73,415,30,"\nVERSIÓN: 01\nFECHA: ____/____/________",7,True,True)
        widths=[47,41,47,59,59,76,35,35,47,59,83]
        headers=["FECHA","HORA","TIPO DE\nAGREGADO","PROVEEDOR","TEMPERATURA EN\nACOPIO (°C)","HALLAZGOS SEGÚN\nINSPECCIÓN VISUAL","M1\n(g)","M2\n(g)","HUMEDAD\nTOTAL (%)","FIRMA DEL\nLABORATORISTA","FIRMA DEL INGENIERO DE\nPRODUCCIÓN Y CONTROL\nDE CALIDAD"]
        x=12
        for w,t in zip(widths,headers):
            box(x,104,w,32,True)
            label(x,104,w,32,t,5.8)
            x+=w
        top=136
        group_height=min(92 if full else 56,(548 if full else 174)//max(len(takes),1))
        for i in takes:
            height=group_height/len(measured[i])
            for j,m in enumerate(measured[i]):
                k=str(i)+m
                wet,dry=data.get("wh"+k,""),data.get("ws"+k,"")
                vals=[date.fromisoformat(day).strftime("%d/%m/%Y"),data.get("hora"+str(i),""),m,
                      *[data.get(p+k,"") for p in ("proveedor","temp","hallazgo")],wet,dry,moisture_result(wet,dry),data.get("firma"+k,"")]
                x=12
                for col,(w,v) in enumerate(zip(widths,vals)):
                    box(x,top+j*height,w,height)
                    label(x,top+j*height,w,height,v,6.3,col==8)
                    x+=w
            box(x,top,83,group_height)
            approval=data.get(f"aval{i}",{})
            if image and approval.get("user")==ADMIN_USERNAME and approval.get("image")==fingerprint:
                if len(pages) not in photos:photos[len(pages)]=[("Engineer",pdf_jpeg(image))]
                _,iw,ih,_=photos[len(pages)][0][1]
                signature_height=group_height-18
                scale=min(72/iw,signature_height/ih)
                cmds.append(f"q {iw*scale:.2f} 0 0 {ih*scale:.2f} {x+(83-iw*scale)/2:.2f} {396-top-signature_height-1} cm /Engineer Do Q".encode())
                label(x,top+group_height-17,83,10,FUNDIDA_ENGINEER,5.3)
                label(x,top+group_height-8,83,8,approval["stamp"].replace(" ","\n",1),4)
            else:
                cmds.append(f"{x+6} {396-top-group_height+9} m {x+77} {396-top-group_height+9} l S".encode())
            top+=group_height
        if offset+len(takes)<len(groups):
            cmds.append(b"Q")
            continue
        footer=top
        baseline=396-footer-55
        for x,w in [(12,282),(294,59),(353,247)]:box(x,footer,w,34)
        label(12,footer,282,34,"% W (MÉTODO SECADO) = 100 × (m1 − m2) / m2".replace("−","-"),7,True)
        label(294,footer,59,34,"DONDE:",6.5,True)
        label(353,footer,247,34,"W = Contenido de humedad total (%)\nm1 = Masa del material húmedo en condiciones naturales (g)\nm2 = Masa final del material seco (g)",6.4,True,True)
        for x,w,key,title in [(12,282,"elaboro","Elaboró"),(294,306,"reviso","Revisó")]:
            box(x,footer+34,w,27)
            label(x,footer+34,60,27,title+":",7,True)
            label(x+60,footer+34,w-72,20,data.get(key,""),7,True)
            cmds.append(f"{x+60} {baseline} m {x+w-12} {baseline} l S".encode())
        cmds.append(b"Q")
    return assemble_pdf(pages,photos,{},False,False,False,False,"",moisture_letter=792 if full else 396)


def moisture_page(token, day, saved=False, form=None, error="",username=""):
    with connect(SAMPLES_DB) as db:
        row=db.execute("SELECT revision, readings, author, stamp FROM aggregate_moisture WHERE day=?",(day,)).fetchone()
        history=db.execute("SELECT day FROM aggregate_moisture ORDER BY day DESC").fetchall()
    values=json.loads(row[1]) if row else {}
    def value(k):
        return escape(form.get(k,[""])[0] if form is not None else values.get(k,""),quote=True)
    rev=value("revision") if form is not None else (row[0] if row else 0)
    blocks=[]
    day_label=date.fromisoformat(day).strftime("%d/%m/%Y")
    image=admin_report_signature(ADMIN_USERNAME)
    fingerprint=sha256(image.encode()).hexdigest() if image else ""
    def engineering(i):
        approval=values.get(f"aval{i}") or {}
        signed=(form is None and image and approval.get("user")==ADMIN_USERNAME and approval.get("image")==fingerprint)
        mark=(f'<div class="signed"><img src="{escape(image,quote=True)}" alt="Firma de {FUNDIDA_ENGINEER}">'
              f'<small>{FUNDIDA_ENGINEER}</small><time>{escape(approval["stamp"])}</time></div>') if signed else ""
        control=""
        if username==ADMIN_USERNAME and image:
            control=f'<label class="controls"><input type="checkbox" name="aval{i}" value="1"> Firmar toma {i} al guardar</label>'
        return f'<td rowspan="2" class="eng">{mark}{control}<span class="ink"></span></td>'
    def field(key,label,limit,attrs=""):
        return f'<input name="{key}" aria-label="{label}" maxlength="{limit}" value="{value(key)}" {attrs}><span class="paper">{value(key)}</span>'
    count=max(moisture_slots(form if form is not None else values))
    expanded=count>=5
    for i in range(1,max(count,5)+1):
        rows=[]
        for m in AGGREGATES:
            k=f"{i}{m}"
            def cell(prefix,label,maxlen,attrs=""):
                return f'<td data-title="{label}">{field(prefix+k,label+" · "+m+" "+str(i),maxlen,attrs)}</td>'
            try:
                wt=moisture_result(value("wh"+k),value("ws"+k))
            except ValueError:
                wt=""
            hour=(f'<span class="system-stamp">{escape(local_timestamp()[11:16])} · Hora automática</span>' if m=="Arena" else '<span class="hour-copy"></span>')
            mass='class="mass" inputmode="decimal"'
            rows.append(f"""<tr class="reading-row">
            <td class="date">{day_label}</td><td data-title="Hora">{hour}</td><td class="kind">{m}</td>
            {cell("proveedor","Proveedor",45)}{cell("temp","Temperatura en acopio (°C)",8,'inputmode="decimal"')}
            {cell("hallazgo","Hallazgos según inspección visual",90,'list="findings"')}
            {cell("wh","M1 húmeda (g)",14,mass)}{cell("ws","M2 seca (g)",14,mass)}
            <td data-title="Humedad total"><output aria-live="polite">{wt}</output></td>
            {cell("firma","Firma del laboratorista",42)}{engineering(i) if m=="Arena" else ""}</tr>""")
        hidden=" hidden" if i>count else ""
        blocks.append(f'<tbody{hidden}>{"".join(rows)}</tbody>')
    links="".join(f'<a class="back" href="{MOISTURE}?fecha={d}">{date.fromisoformat(d):%d/%m/%Y}</a>' for d, in history)
    stamp=f"Último guardado · {escape(row[2])} · {escape(row[3])}" if row else "Jornada sin guardar"
    return f"""<div id="moisture"><div class="controls"><a class="back" href="/concreto">← Concreto</a>
    <form class="report-actions" action="{MOISTURE}"><label>Consultar fecha <input type="date" name="fecha" value="{day}" required></label>
    <button>Consultar</button></form><small>{WORK_SITE} · {stamp}</small>
    <p role="alert" style="color:#a32900">{escape(error)}</p><p role="status">{'Jornada guardada.' if saved and row else ''}</p>
    <p>Registra una hora por toma para arena y grava. La firma puede quedar en blanco para firmar a mano.</p></div>
    <form action="{MOISTURE}" method="post" id="weights">
    <input type="hidden" name="sesion" value="{escape(token)}"><input type="hidden" name="fecha" value="{day}">
    <input type="hidden" name="revision" value="{rev}">
    <datalist id="findings"><option>Sin novedades visibles</option><option>Material húmedo</option><option>Agua acumulada</option><option>Presencia de finos</option><option>Material contaminado</option></datalist>
    <div class="sheet"><div class="mast"><div>{loconstruimos_logo('moisture-logo')}</div>
    <div>SISTEMA DE GESTIÓN DE LA CALIDAD<br>ASEGURAMIENTO DE CALIDAD<br>REGISTRO DE DATOS DE HUMEDAD EN AGREGADOS<br>AÑO DE VIGENCIA: 2027
    <div class="code">VERSIÓN: 01<br>FECHA: ____/____/________</div></div><div class="empty"></div></div>
    <table aria-label="Registro de datos de humedad en agregados"><colgroup>{''.join(f'<col style="width:{x}%">' for x in [8,7,8,10,10,13,6,6,8,10,14])}</colgroup>
    <thead><tr><th>Fecha</th><th>Hora</th><th>Tipo de agregado</th><th>Proveedor</th><th>Temperatura en acopio (°C)</th><th>Hallazgos según inspección visual</th><th>M1<br>(g)</th><th>M2<br>(g)</th><th>Humedad total (%)</th><th>Firma del laboratorista</th><th>Firma del ingeniero de producción y control de calidad</th></tr></thead>
    {''.join(blocks)}</table>
    <div class="formula"><strong>% W (MÉTODO SECADO) = 100 × (m1 − m2) / m2</strong><b>DONDE:</b>
    <div>W = Contenido de humedad total (%)<br>m1 = Masa del material húmedo en condiciones naturales (g)<br>m2 = Masa final del material seco (g)</div></div>
    <div class="by"><label>Elaboró: {field('elaboro','Elaboró',60)}</label><label>Revisó: {field('reviso','Revisó',60)}</label></div></div>
    <div class="report-actions controls">
    <button type="button" id="add-two" {'hidden' if expanded else ''}>＋ Agregar 2 registros</button>
    <span id="total-rows" aria-live="polite"></span>
    <button>Guardar jornada</button><a class="back" id="half-pdf" href="{MOISTURE}?fecha={day}&amp;pdf=1" target="_blank" rel="noopener">Descargar PDF</a></div></form>
    <details class="controls"><summary>Jornadas guardadas · {len(history)}</summary><div class="report-actions">{links}</div></details></div>""" + MOISTURE_UI


MOISTURE_UI = """
<style>
#weights #add-two{background:#aa4600;color:white;min-height:46px;border-radius:10px}
#weights .sheet{background:white;color:#111;font:12px Arial,sans-serif;border:1px solid #111}
#weights .mast,#weights .formula,#weights .by{display:grid;grid-template-columns:15% 71% 14%;align-items:stretch;font-weight:bold}
#weights .mast>div,#weights .formula>*,#weights .by label{display:block;margin:0;padding:6px;border:1px solid #111;align-content:center;color:#111;font-size:inherit}
#weights .mast img{display:block;margin:auto;max-width:100%;width:130px;max-height:100px;object-fit:contain}
#weights .code{margin-top:6px;line-height:1.3}
#weights table{width:100%;table-layout:fixed;border-collapse:collapse;margin:0;font:inherit;color:inherit}
#weights th,#weights td{padding:3px 1px;text-align:center;vertical-align:middle;border:1px solid #111;background:white;color:#111;font:inherit;overflow-wrap:anywhere}
#weights th{text-transform:uppercase;background:#ccc}
#weights input:not([type=hidden]){box-sizing:border-box;width:100%;min-width:0;padding:6px 2px;margin:0;font:inherit;text-align:center;background:#fffaf3;border:1px solid #e6ceb5;border-radius:3px;color:#111}
#weights output{font-weight:bold;color:#883700}
#weights .formula{grid-template-columns:48% 10% 42%}
#weights .by{grid-template-columns:48% 52%}
#weights .by label,#weights .formula strong{text-align:center}
#weights .by input:not([type=hidden]){width:70%;border:0;border-bottom:1px solid;border-radius:0}
#weights .eng img{display:block;width:100%;height:42px;object-fit:contain}
#weights .eng :is(small,time){display:block;font-size:10px}
#weights .eng .controls{font-size:12px;cursor:pointer}
#weights .eng input[type=checkbox]{width:17px;height:17px;vertical-align:middle}
#weights .eng .ink{display:block;width:90%;margin:1em auto 0;border-bottom:1px solid #555}
#weights .signed ~ .ink{display:none}
#weights .paper,#weights [hidden]{display:none!important}
@media screen and (max-width:1050px){
#weights .sheet{font-size:14px;border:0}
#weights .mast{grid-template-columns:26% 74%;font-size:11px}
#weights .empty,#weights thead,#weights colgroup,#weights .date{display:none}
#weights table,#weights tbody{display:block}
#weights tbody{margin:14px 0;border:1px solid #c1a282}
#weights tr{display:grid;grid-template-columns:1fr 1fr;padding:8px;gap:8px}
#weights td{display:block;border:none;text-align:left;min-width:0}
#weights td:before{content:attr(data-title);display:block;font-size:12px;margin-bottom:4px}
#weights td.kind{grid-area:1/1;font-size:18px;font-weight:bold;color:#823800}
#weights td:nth-child(6),#weights td:nth-child(10),#weights td:last-child{grid-column:1/-1}
#weights input:not([type=hidden]){font-size:16px}
#weights .formula,#weights .by{display:block}}
@page{size:8.5in 5.5in;margin:5mm}
@media print{
body:has(#weights),body:has(#weights) main,#moisture,#weights{padding:0!important;margin:0!important;max-width:none!important;width:100%!important;display:block!important;background:white!important}
header,nav,.page-heading,.format-choice,#moisture .controls,#weights input{display:none!important}
#weights .sheet{font:8pt Arial,sans-serif;print-color-adjust:exact;-webkit-print-color-adjust:exact}
#weights tbody[hidden]{display:none!important} #weights tbody{break-inside:avoid} #weights .mast>div{padding:3px} #weights .mast{line-height:1.05} #weights table{min-width:0!important} #weights .sheet{break-inside:avoid}
#weights .eng img{height:7mm}
#weights .eng small{font-size:5.7pt}
#weights .eng time{font-size:5pt}
#weights th{font-size:7pt}
#weights .reading-row td{height:8mm;padding:0 1px}
#weights .paper{display:inline!important}
#weights .mast img{max-height:29mm}
#weights .by .paper{display:inline-block!important;width:72%;border-bottom:1px solid;min-height:4mm;overflow-wrap:anywhere}
#weights .formula>*{font-size:7.5pt}
#weights output{color:black}
}
</style>
<script>
(()=>{
 const form=document.getElementById('weights');
 let dirty=Boolean(document.querySelector('#moisture [role=alert]')?.textContent.trim());
 const grams=v=>{
   v=v.trim().replace(',','.');
   if(!/^[0-9]{1,9}([.][0-9]{1,4})?$/.test(v))return null;
   const [a,b='']=v.split('.');
   return BigInt(a+b.padEnd(4,'0'));
 };
 function bindReading(group){
   const [wet,dry]=group.querySelectorAll('.mass'),out=group.querySelector('output');
   function calc(){
     const w=grams(wet.value),s=grams(dry.value);
     group.classList.toggle('used',Array.from(group.querySelectorAll('input:not([type=time]):not([type=checkbox])')).some(x=>x.value.trim()));
     const pair=group.closest('tbody');
     pair.querySelectorAll('.hour-copy').forEach(x=>x.textContent=displayCO(pair.querySelector('input[type=time]').value));
     group.querySelectorAll('input:not([type=checkbox])').forEach(x=>{if(x.type!=='time')x.nextElementSibling.textContent=x.value});
     dry.setCustomValidity('');
     if(w===null||s===null){out.value='';return}
     if(!s||w<s){out.value='Revisar';dry.setCustomValidity(!s?'M2 debe ser mayor que cero':'M1 debe ser mayor o igual a M2');return}
     const n=((w-s)*20000n+s)/(2n*s);
     out.value=(n/100n)+','+String(n%100n).padStart(2,'0')+' %';
   }
   group.addEventListener('input',e=>{
     if(e.target.type!=='checkbox'){
       const pair=group.closest('tbody');
       pair.querySelector('.signed')?.remove();
       const box=pair.querySelector('input[type=checkbox]');
       if(box)box.checked=false;
     }
     calc();
   });calc();
 }
 form.querySelectorAll('tr.reading-row').forEach(bindReading);
 const extra=document.getElementById('add-two');
 const more=Array.from(form.querySelectorAll('tbody[hidden]'));
 more.forEach(pair=>pair.querySelectorAll('input').forEach(x=>x.disabled=true));
 extra.onclick=()=>{
   const pair=more.shift(); if(!pair)return;
   pair.hidden=false;pair.querySelectorAll("input").forEach(x=>x.disabled=false);
   extra.hidden=more.length===0;
   pair.querySelector("input[type=time]").focus();
 };
 function updateTotal(){
   const total=Array.from(form.querySelectorAll('output')).filter(o=>o.value.endsWith('%')).length;
   document.getElementById('total-rows').textContent=total+' de 10 registros · '+(total>10?'Carta':'Media carta');
 }
 form.addEventListener('input',updateTotal);updateTotal();
 document.getElementById('half-pdf').onclick=e=>{
   if(dirty){e.preventDefault();alert('Guarda la jornada antes de abrir el PDF.')}
 };
 form.querySelectorAll('.by input').forEach(x=>{const sync=()=>x.nextElementSibling.textContent=x.value;x.oninput=sync;sync()});
 form.addEventListener('input',()=>{dirty=true;document.querySelector('#moisture [role=status]').textContent='Cambios sin guardar'});
 form.onsubmit=()=>{dirty=false};
 window.addEventListener('beforeunload',e=>{if(dirty){e.preventDefault();e.returnValue=''}});
})();
</script>"""


def concrete_hub(username):
    destinations = (
        ("/concreto/registros", "Registros de asentamientos y muestras",
         "Diligencia un ensayo, consulta el historial y revisa los registros de fundida.", "registros", "Abrir registros"),
        (MOISTURE, "Humedad de agregados", "Registra tres tomas diarias de arena y grava.", "humedad", "Registrar humedad"),
        ("/concreto/disenos", "Diseños",
         ("Crea diseños de mezcla o registra uno a partir de una foto." if username == ADMIN_USERNAME
          else "Consulta los nombres de los diseños de mezcla disponibles."), "disenos", "Abrir diseños"),
        ("/concreto/resistencias", "Resistencias",
         "Elige la muestra de obra, registra los fallos y consulta su evolución.", "resistencias", "Abrir resistencias"),
    )
    if can_build_concrete_report(username):
        destinations+=((DAILY_PDF,"Informes generales","Descarga los informes guardados por fecha.","reclamo","Ver informes"),)
        destinations+=((ALBUM_PATH,ALBUM_ROOT,"Consulta las fotos por fecha, tipo de concreto y remisión.","fotos","Abrir carpetas"),)
        destinations+=((CLAIM_ROUTE,CLAIM_TITLE,"Contrasta el registro de cargue con el diseño y analiza las resistencias.","reclamo","Preparar reclamación"),)
    cards = "".join(
        f'<a class="card interactive-card" href="{route}">'
        f'<span class="card-art" aria-hidden="true">{concrete_art(service)}</span>'
        f'<span class="card-copy"><strong>{title}</strong><span>{description}</span></span>'
        f'<span class="card-action">{action}</span></a>'
        for route, title, description, service, action in destinations
    )
    return f'<nav class="dashboard-grid concrete-hub" aria-label="Secciones de Concreto">{cards}</nav>'


def concrete_design_catalog():
    designs = "".join(f"<li>{escape(name)}</li>" for name in mix_names())
    listing = f"<ul>{designs}</ul>" if designs else "<p>Aún no hay diseños registrados.</p>"
    return ('<a class="back" href="/concreto">Volver a Concreto</a>'
            f'<section class="module"><h2>Diseños disponibles</h2>{listing}</section>')


DAILY_PATH = "/concreto/carpetas"
DAILY_PDF = "/concreto/informes-diarios"


def daily_revision(db, day):
    return json.dumps(db.execute("""SELECT id,revision FROM samples
        WHERE sample_date=? AND deleted_at IS NULL ORDER BY id""",(day,)).fetchall())


def daily_folders(month, reports, manager):
    from calendar import monthrange
    first = date.fromisoformat(month+"-01") if month else date.min
    last = first.replace(day=monthrange(first.year,first.month)[1]) if month else date.max
    path = DAILY_PDF if reports else DAILY_PATH
    with connect(SAMPLES_DB) as db:
        days = dict(db.execute("""SELECT sample_date,count(*) FROM samples
            WHERE sample_date BETWEEN ? AND ? AND deleted_at IS NULL GROUP BY sample_date""",
            (str(first),str(last))))
        issued = {d:(rev,stamp) for d,rev,stamp in db.execute(
            "SELECT day,revision,issued FROM daily_reports WHERE day BETWEEN ? AND ? AND issued IS NOT NULL AND length(pdf)>0",
            (str(first),str(last)))} if manager else {}
        links = []
        for day in sorted(issued if reports else days, reverse=True):
            d = date.fromisoformat(day)
            count = days.get(day,0)
            rev, stamp = issued.get(day,(None,None))
            state = "Sin PDF guardado"
            if stamp:
                state = ("Generado" if rev==daily_revision(db,day) else "Por actualizar") if count else "Solo archivo"
            status = f'<span>Informe · {state}</span>' if manager else ''
            download = ""
            if stamp:
                download = f'<a href="{DAILY_PDF}/pdf?fecha={day}">Descargar PDF del {stamp[8:10]}/{stamp[5:7]}/{stamp[:4]} · {stamp[11:16]}</a>'
            generate = ""
            if manager and count and stamp:
                generate = f'<a href="/concreto/fundida/pdf?fecha={day}&amp;solo_descarga=1">Descargar versión técnica actual (sin sustituir el PDF guardado)</a>'
            elif manager and count:
                generate = f'<a href="/concreto/fundida/pdf?fecha={day}">Generar informe</a>'
            weekday = ("Lunes","Martes","Miércoles","Jueves","Viernes","Sábado","Domingo")[d.weekday()]
            amount = "1 registro" if count==1 else f"{count} registros"
            heading = f"<strong>📁 {weekday} · {d:%d/%m/%Y}</strong>"
            if count:
                heading = f'<a href="/concreto/registros?fecha={day}">{heading}<span>{amount} · Ver registros →</span></a>'
            links.append(f'<div data-folder="{state if manager else "Con registros"}" class="day-folder">{heading}{status}{download}{generate}</div>')
    filters = ("Generado","Por actualizar","Solo archivo") if reports else ("Sin PDF guardado","Generado","Por actualizar")
    adjacent = "".join(f'<a class="back" href="{path}?mes={d:%Y-%m}">{label}</a>' for d,label in (
        (first-timedelta(days=1),"← Anterior"),(last+timedelta(days=1),"Siguiente →"))) if month else ""
    switch = f'<a class="back" href="{DAILY_PATH if reports else DAILY_PDF}?mes={month}">{"Asentamientos" if reports else "Informes generales"}</a>' if manager else ""
    note = ("Se muestra el último PDF guardado de cada fecha. Para generar un informe nuevo, abre Asentamientos." if reports else
            "Cada carpeta reúne los ensayos registrados en esa fecha.")
    summary = (f"Informes guardados · {len(links)}" if reports else f"Días con registros · {len(links)} · Ensayos · {sum(days.values())}")
    empty = ("No hay informes generales guardados este mes." if reports else "No hay asentamientos registrados este mes.")
    if not reports:
        switch = f'<a class="back" href="/concreto/registros">← Registros de asentamientos y muestras</a>'
        if month:
            adjacent += f'<a class="back" href="{DAILY_PATH}">Todas las fechas</a>'
        else:
            empty = "Todavía no hay asentamientos registrados."
    else:
        switch = '<a class="back" href="/concreto">← Concreto</a> '+switch
    period = month[5:]+"/"+month[:4] if month else "Todas las fechas"
    return f"""{switch}
    <section class="module"><h2>{period} · {summary}</h2>
    <p>{note}</p><form class="report-actions" method="get" action="{path}">{adjacent}
    <label>Mes<input type="month" name="mes" value="{month}" required></label><button>Consultar</button>
    <label {"" if manager and links else "hidden"}>Mostrar<select id="day-filter"><option value="">Todas las carpetas</option>
    {''.join(f'<option>{f}</option>' for f in filters)}</select></label></form>
    <style>.day-list{{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,245px),1fr));gap:12px;margin-top:16px}}
    .day-folder{{border:1px solid #f3c598;border-radius:16px;padding:16px;background:#fffaf4}}

    .day-folder a,.day-folder span{{display:block;margin:6px 0;color:#883a00}}
    .day-folder span{{color:#563e2d}}.day-folder[data-folder="Generado"]>span{{color:#126035}}
    </style><div class="day-list">{''.join(links)}</div>
    <p id="no-days" {'hidden' if links else ''}>{'No hay fechas para esta selección.' if links else empty}</p></section>
    <script>const filterDays=document.getElementById('day-filter');
    filterDays.onchange=()=>{{let n=0;for(const item of document.querySelectorAll('[data-folder]')){{
    item.hidden=!!filterDays.value && item.dataset.folder!==filterDays.value;if(!item.hidden)n++;
    }}document.getElementById('no-days').hidden=n>0;}};</script>"""


def registration_start(day):
    return f"""
<a class="back" href="/concreto">← Concreto</a>
<form class="concrete-start" method="get" action="/concreto/registrar">
<input type="hidden" name="fecha" value="{day}">
<button class="concrete-primary" type="submit">Registrar Asentamiento Nuevo</button>
</form>
<a href="{DAILY_PATH}" style="display:flex;align-items:center;gap:16px;padding:22px;margin:16px 0;border-radius:18px;background:#fff4e5;border:1px solid #ffc883;text-decoration:none;color:#592700">
<span style="font-size:38px" aria-hidden="true">📁</span><span><strong style="font-size:1.3rem">Asentamientos</strong><br>Ver todas las carpetas por fecha</span><span style="margin-left:auto">→</span></a>"""


def concrete_history(day, saved=False, token="", username="", deleted=False):
    can_report = can_build_concrete_report(username)
    album_button=f'<button type="submit" formaction="{ALBUM_PATH}">Fotos de la fundida</button>' if can_report else ""
    pdf_button = '<button type="submit" formaction="/concreto/fundida/pdf">Generar informe PDF</button>' if can_report else ""
    asc_link = ('<button type="submit" formaction="/concreto/registros/asc-fo-07">Descargar registro de muestras en Excel</button>'
                if can_report else "")
    def actions(identifier, revision):
        report = f'<a href="/concreto/informe/{identifier}">Ver informe</a> <a href="/concreto/registros/asc-fo-19/{identifier}">Excel de asentamientos</a>' if can_report else ""
        return f"""
<div class="concrete-row-actions"><a class="concrete-edit" href="/concreto/editar/{identifier}">Editar</a>{report}
<form method="post" action="/concreto/eliminar/{identifier}" class="concrete-delete-form">
<input type="hidden" name="sesion" value="{escape(token, quote=True)}">
<input type="hidden" name="revision" value="{revision}">
<input type="hidden" name="confirmar" value="">
<button class="concrete-delete" type="submit">Eliminar</button>
</form></div>"""
    with connect(SAMPLES_DB) as db:
        recent = db.execute("""
            SELECT id, sample_time, remision, elemento, slump, json_remove(metadata,'$.foto_extension','$.foto_aire','$.foto_temperatura'), revision
            FROM samples WHERE sample_date = ? AND deleted_at IS NULL ORDER BY time(sample_time), id
        """, (day,)).fetchall()
    rows = []
    samples = 0
    for sample_id, hour, remision, element, reading, raw, revision in recent:
        meta = json.loads(raw)
        sampled = concrete_record_type(meta) == "Asentamiento y muestra"
        samples += int(sampled)
        metric = measurement_settings(meta)[0]
        code = meta.get("codigo_muestra") or (f"{sample_id:05d}" if sampled else "")
        count = meta.get("cantidad_muestras")
        details = " · ".join(filter(None, (code, f"Cantidad {count}" if count else "", meta.get("especimenes"))))
        for age in SAMPLE_AGES:
            pct=sample_percent(meta,age)
            if pct is not None:
                details+=f" · {age} días: {pct} %"
        if sampled:
            total=sample_total(meta)
            details+=" · Total de la muestra: "+(f"{total} %" if total is not None else "Pendiente")
        notice=""
        if sampled and needs_witnesses(meta):
            missing=sum(not meta.get(key) for key in WITNESSES)
            notice=(f'<div style="color:#ad2800"><b>Alerta · Testigos a 56 días</b> · {missing} de 3 pendientes</div>'
                    if missing else '<div>Testigos a 56 días · 3 de 3 registrados</div>')
        if sampled:
            notice+=''.join(f'<div style="color:#a12400"><b>Alerta · {escape(message)}</b></div>' for message in sample_alerts(meta))
        location = element_identification(element,meta)
        mix = meta.get("mezcla","")
        rows.append(f"""
        <article class="sample-entry" data-kind="{'si' if sampled else 'no'}">
        <div><small>{escape(hour)} · {escape(remision or 'Sin remisión')}</small>
        <h3>{escape(location)}</h3>{escape(mix)}</div>
        <div>{escape(metric)}<br>{result_html(reading,meta)}</div>
        <div><b>{"Con muestra" if sampled else "Sin muestra"}</b><br>{escape(details)}{notice}</div>
        {f'<a href="/concreto/resistencias?muestra={sample_id}">Registrar resistencias</a>' if sampled else ""}
        {actions(sample_id,revision)}</article>""")
    history = f"""
    <div class="sample-tip">{len(rows)} registros del día · {samples} con muestra · {len(rows)-samples} sin muestra</div>
    <div class="sample-form">
    <label>Buscar en esta fecha<input type="search" id="sample-search" placeholder="Remisión, código, diseño o elemento"></label>
    <label>Tipo de registro<select id="sample-filter"><option value="">Todos</option><option value="si">Con muestra</option><option value="no">Sin muestra</option></select></label></div>
    <p id="sample-total" role="status"></p>
    <div id="sample-results">{"".join(rows)}</div>
    <script>
    (()=>{{
      const search=document.getElementById('sample-search'), filter=document.getElementById('sample-filter');
      const entries=Array.from(document.querySelectorAll('#sample-results article'));
      const norm=s=>s.toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g,'');
      function refresh(){{
        const term=norm(search.value.trim());
        let n=0;
        for(const item of entries){{
          item.hidden=!!((filter.value && item.dataset.kind!==filter.value)|| !norm(item.textContent).includes(term));
          if(!item.hidden)n++;
        }}
        document.getElementById('sample-total').textContent=n? n+' de '+entries.length+' registros visibles':'Sin coincidencias para esta fecha';
      }}
      search.oninput=filter.onchange=refresh;
      refresh();
    }})();
    </script>""" if rows else '<p>No hay pruebas ni muestras registradas para esta fecha.</p>'
    status = '<p role="status">Registro guardado.</p>' if saved else '<p role="status">Registro eliminado.</p>' if deleted else ""
    return f"""
<a class="back" href="/concreto/registros">Registros de asentamientos y muestras</a> /
<a class="back" href="{DAILY_PATH}">📁 Asentamientos</a>
<section class="module"><h2>📁 {day[8:]}/{day[5:7]}/{day[:4]}</h2>
{('<a class="back" href="'+DAILY_PDF+'?mes='+day[:7]+'">📁 Informes generales</a>') if can_report else ""}
{status}
<form method="get" action="/concreto/registros" class="report-actions">
<label for="fecha-fundida">Fecha de la fundida</label>
<input id="fecha-fundida" type="date" name="fecha" value="{day}" required>
<button type="submit">Consultar fecha</button>
{pdf_button}
{album_button}
{asc_link}
{'<button type="submit" formaction="/concreto/registros/asc-fo-19">Descargar asentamientos en Excel</button>' if can_report else ""}
</form>
{history}</section>
<script>
for (const form of document.querySelectorAll('.concrete-delete-form')) {{
  form.addEventListener('submit', event => {{
    if (!window.confirm('¿Estás seguro de eliminar este archivo?')) {{
      event.preventDefault();
      return;
    }}
    form.elements.confirmar.value = 'si';
  }});
}}
</script>
"""


def fundida_sector_key(row, metadata):
    return (metadata.get("obra") or "", element_identification(row[3], metadata),
            metadata.get("frente") or "")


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


def engineering_criterion(reading, metadata):
    classification = concrete_comparison(reading, metadata)
    metric, unit, _, _ = measurement_settings(metadata)
    measured = measurement_value(reading, metadata)
    observed = f"{metric}: {measurement_label(reading, metadata)} {unit}."
    if classification == "Sin criterio comparable":
        missing = [label for key, label in (("objetivo", "valor objetivo"), ("tolerancia", "tolerancia"))
                   if not metadata.get(key)]
        pending = " y ".join(missing) or "criterio de control"
        return f"{observed} Resultado sin clasificación. Validar {pending} con la ficha de mezcla y la especificación aplicable."

    target = measurement_value(metadata["objetivo"], metadata)
    tolerance = measurement_value(metadata["tolerancia"], metadata)
    low, high = max(Decimal(0), target - tolerance), target + tolerance
    delta = measured - target
    details = (f"Objetivo: {target:.2f} {unit}. Tolerancia: ±{tolerance:.2f} {unit}. "
               f"Intervalo consignado: {low:.2f} a {high:.2f} {unit}. Desviación frente al objetivo: {delta:+.2f} {unit}.")
    if measured < low:
        result = f"Lectura fuera del intervalo: {low - measured:.2f} {unit} por debajo del límite inferior."
    elif measured > high:
        result = f"Lectura fuera del intervalo: {measured - high:.2f} {unit} por encima del límite superior."
    else:
        result = "Lectura dentro del intervalo consignado para el control de consistencia. " + ACCEPTANCE_TEXT
    return f"{observed} {details} {result}"


def fundida_field_finding(metadata):
    return (
        metadata.get("concepto_observacion") in {"lateral", "colapso", "segregacion", "exudacion", "extension_irregular"}
        or metadata.get("aspecto_observado") in {"Con segregación visible", "Con exudación visible"}
        or metadata.get("forma") in {"Desplazamiento lateral", "Colapso", "Extensión irregular"}
        or metadata.get("incidencia_ensayo") in {"interrupcion", "repeticion"}
    )


def fundida_corrective_rows(metadata, classification):
    if classification != "Fuera del intervalo":
        return []
    actions = [CORRECTION_ACTIONS[key] for key in metadata.get("correcciones_realizadas", []) if key in CORRECTION_ACTIONS]
    if not actions:
        return [("Estado de correcciones", "", "Sin correcciones ejecutadas registradas para esta remisión.")]
    details = " ".join(actions)
    author = metadata.get("correcciones_usuario")
    recorded_at = metadata.get("correcciones_fecha")
    rows = [("Correcciones realizadas", "", details),
            ("Soporte de la corrección", "", metadata.get("soporte_correccion", ""))]
    if author and recorded_at:
        rows.append(("Registro de la corrección", "", f"{author} · {recorded_at}"))
    return rows


def fundida_follow_up(entries, ratings):
    outside, pending, findings = [], [], []
    for (row, metadata), state in zip(entries, ratings):
        identifier, hour, remision = row[:3]
        reference = f"{remision} (registro {identifier:05d}, {hour})" if remision else f"Registro {identifier:05d} ({hour})"
        if state == "Fuera del intervalo":
            outside.append(reference)
        elif state == "Sin criterio comparable":
            pending.append(reference)
        if fundida_field_finding(metadata):
            findings.append(reference)
    actions = []
    if outside:
        actions.append(("Desviaciones por revisar", "", f"{'; '.join(outside)}. "
                        "Consultar el estado de las correcciones registradas en cada remisión y verificar el registro de cargue, el soporte de humedad "
                        "y la decisión de disposición que corresponda. Informar a la interventoría según el procedimiento del proyecto."))
    if pending:
        actions.append(("Verificación documental", "", f"{'; '.join(pending)}. "
                        "Confirmar en la ficha de mezcla y la especificación aplicable los valores de referencia, "
                        "y registrar la evaluación una vez estén validados."))
    if findings:
        actions.append(("Incidencias de campo", "", f"{'; '.join(findings)}. "
                        "Contrastar lo observado con la evidencia del ensayo. El responsable debe definir si procede "
                        "una verificación complementaria y dejar constancia de su decisión."))
    return actions


def sector_control_rows(group):
    readings = {}
    classifications = []
    samples = 0
    documented = 0
    flagged = []
    for row, metadata in group:
        key = (metadata.get("mezcla") or "Diseño sin identificar", measurement_method(metadata))
        readings.setdefault(key, []).append(measurement_value(row[4], metadata))
        classification = concrete_comparison(row[4], metadata)
        classifications.append(classification)
        if classification == "Fuera del intervalo":
            flagged.append(f"{row[0]:05d}")
        documented += any(source for _, _, source in sample_photos(row[6], metadata))
        samples += concrete_record_type(metadata) == "Asentamiento y muestra"
    rows = [
        ("Alcance del control", "", ("Se efectuó una medición de concreto fresco" if len(group)==1 else f"Se efectuaron {len(group)} mediciones de concreto fresco") + (". No se consignó moldeo de muestras." if not samples else ". Se consignó moldeo de muestras en un registro." if samples==1 else f". Se consignó moldeo de muestras en {samples} registros.")),
    ]
    for (design, method), values in readings.items():
        metric, unit, _, _ = MEASUREMENT_SETTINGS[method]
        statistics = (f"Para {design}, {metric.lower()} medido: {values[0]:.2f} {unit}." if len(values)==1 else f"Para {design}, {len(values)} lecturas de {metric.lower()} entre {min(values):.2f} y {max(values):.2f} {unit}.")
        if len(values) > 1 and design != "Diseño sin identificar":
            average = sum(values) / len(values)
            statistics += f" Promedio descriptivo: {average:.2f} {unit}; amplitud: {max(values)-min(values):.2f} {unit}."
        rows.append(("Resultados por diseño y método", "", statistics))
    rows.append(("Evaluación del sector", "",
        f"{classifications.count('Dentro del intervalo')} dentro del criterio registrado, "
        f"{classifications.count('Fuera del intervalo')} fuera y "
        f"{classifications.count('Sin criterio comparable')} pendientes de comparación."
    ))
    if flagged:
        rows.append(("Registros para revisión", "", "Fuera del intervalo consignado: " + ", ".join(flagged) + "."))
    if documented:
        rows.append(("Soporte fotográfico", "", f"{documented} de {len(group)} registros tienen evidencia fotográfica."))
    return rows


LOAD_OCR = """
  function loadOCR() {
    if (window.Tesseract) return Promise.resolve(window.Tesseract);
    if (!library) library = new Promise((resolve, reject) => {
      const script = document.createElement('script');
      script.src = 'https://cdn.jsdelivr.net/npm/tesseract.js@6.0.1/dist/tesseract.min.js';
      script.onload = () => window.Tesseract ? resolve(window.Tesseract) : reject(new Error('OCR no disponible'));
      script.onerror = reject;
      document.head.append(script);
    }).catch(error => { library = null; throw error; });
    return library;
  }
"""
MIX_PHOTO_SCRIPT = r"""
<script>

(() => {
  const form = document.querySelector('#mix-design-form');
  const inputs = [document.querySelector('#mix-camera'), document.querySelector('#mix-gallery')];
  const preview = document.querySelector('#mix-photo-preview');
  const status = document.querySelector('#mix-photo-status');
  const save = form.querySelector('button[type="submit"]');
  let currentPreview;
  let attempt = 0;
  let library;
  const autoFilled = new Map();
  function fill(field, candidates) {
    if (candidates.length !== 1 || field.value.trim()) return;
    field.value = candidates[0];
    autoFilled.set(field, field.value);
  }
""" + LOAD_OCR + r"""
  function extract(text) {
    const lines = text.normalize('NFC').split(/\r?\n/).map(l => l.trim()).filter(Boolean);
    const names = new Map();
    const strengths = new Map();
    const designLabel = /^(?:(?:nombre|c[oó]digo|referencia)(?:\s+(?:del?|de la)\s+(?:dise[nñ]o|mezcla)(?:\s+de\s+mezcla)?)|dise[nñ]o\s+de\s+mezcla|mezcla)\s*[:=–]\s*(.{2,100})$/i;
    const strengthLabel = /\b(?:resistencia(?:\s+(?:a la compresi[oó]n|de dise[nñ]o|especificada|nominal))*|f\s*['’´]?\s*c)\b/i;
    const strengthValue = /\b(\d{1,3}(?:[ .]\d{3})+|\d+(?:[.,]\d+)?)\s*(MPa|psi|kgf?\s*\/\s*cm[²2])(?=\s|[),;.]|$)/gi;
    for (const line of lines) {
      const design = line.match(designLabel);
      if (design) names.set(design[1].trim().toLowerCase(), design[1].trim());
      if (!strengthLabel.test(line)) continue;
      for (const match of line.matchAll(strengthValue)) {
        const unit = /^mpa$/i.test(match[2]) ? 'MPa' : match[2].toLowerCase().replace(/\s+/g, '');
        const value = match[1].replace(/(?<=\d)\s+(?=\d)/g, ' ');
        strengths.set(value.replace(/\s/g, '') + unit, value + ' ' + unit);
      }
    }
    return {names:[...names.values()], strengths:[...strengths.values()]};
  }
  function listOptions(id, candidates) {
    document.getElementById(id).replaceChildren(...candidates.map(value => {
      const option = document.createElement('option');
      option.value = value;
      return option;
    }));
  }
  for (const input of inputs) input.addEventListener('change', async () => {
    const file = input.files[0];
    if (!file) return;
    input.value = '';
    if (file.size > 20 * 1024 * 1024) {
      status.textContent = 'Elige una foto de hasta 20 MB.';
      return;
    }
    const active = ++attempt;
    for (const [field, value] of autoFilled) {
      if (field.value === value) field.value = '';
    }
    autoFilled.clear();
    listOptions('mix-name-options', []);
    listOptions('mix-strength-options', []);
    if (currentPreview) URL.revokeObjectURL(currentPreview);
    currentPreview = URL.createObjectURL(file);
    preview.src = currentPreview;
    preview.hidden = false;
    save.disabled = true;
    status.textContent = 'Preparando la lectura de la foto…';
    let worker;
    try {
      const api = await loadOCR();
      if (active !== attempt) return;
      const bitmap = await createImageBitmap(file);
      const canvas = document.createElement('canvas');
      const scale = Math.min(1, 2200 / Math.max(bitmap.width, bitmap.height));
      canvas.width = Math.max(1, Math.round(bitmap.width * scale));
      canvas.height = Math.max(1, Math.round(bitmap.height * scale));
      canvas.getContext('2d').drawImage(bitmap, 0, 0, canvas.width, canvas.height);
      bitmap.close();
      worker = await api.createWorker('spa', 1, {
        logger: message => {
          if (active === attempt && message.status === 'recognizing text')
            status.textContent = 'Leyendo la foto… ' + Math.round(message.progress * 100) + '%';
        }
      });
      if (active !== attempt) return;
      const { data } = await worker.recognize(canvas);
      if (active !== attempt) return;
      const { names, strengths } = extract(data.text);
      listOptions('mix-name-options', names);
      listOptions('mix-strength-options', strengths);
      const code = names.map(n=>n.toUpperCase().trim()).find(n=>/^([A-Z]{2,3})-[0-9]+-(28D|A3D|A7D)-[12]-[0-9.]+(?:-(?:MIC|MAC|PIG))*$/.test(n));
      if(code){const [family,psi,age,stone,slump,...adds]=code.split('-');const e=form.elements;e.design_family.value=family;e.design_psi.value=psi;e.design_age.value=age;e.design_stone.value=stone;e.design_slump.value=slump;for(const k of ['MIC','MAC','PIG'])e['design_'+k].checked=adds.includes(k);}
      else {const found=strengths.map(x=>x.match(/([0-9]{3,5})\s*psi/i)).find(Boolean);if(found)form.elements.design_psi.value=found[1];}
      form.elements.design_psi.dispatchEvent(new Event('input',{bubbles:true}));
      const messages = [];
      if (!names.length) messages.push('No se identificó el nombre o código. Diligéncialo o toma otra foto.');
      if (names.length > 1) messages.push('Hay varios nombres o códigos. Escoge el correcto de la lista.');
      if (!strengths.length) messages.push('No se encontró una resistencia con unidad junto a su etiqueta.');
      if (strengths.length > 1) messages.push('Hay varias resistencias. Escoge la correspondiente al diseño.');
      status.textContent = messages.length ? messages.join(' ') : 'Datos detectados. Compruébalos y pulsa Guardar diseño de mezcla.';
    } catch {
      if (active === attempt) status.textContent = 'No se pudo leer la foto. Puedes elegir otra o diligenciar el diseño manualmente.';
    } finally {
      if (worker) { try { await worker.terminate(); } catch {} }
      if (active === attempt) save.disabled = false;
    }
  });
})();
</script>
"""


def concrete_design_page(token, saved=False, error="", values=None):
    values = values or {}
    notice = (
        f'<p class="error" role="alert">{escape(error)}</p>' if error else
        '<p role="status">Diseño de mezcla creado correctamente.</p>' if saved else ""
    )
    name = escape(values.get("nombre_diseno", [""])[0], quote=True)
    resistance = escape(values.get("resistencia_diseno", [""])[0], quote=True)
    with connect(SAMPLES_DB) as db:
        designs = db.execute("SELECT name, resistance, doses FROM concrete_designs ORDER BY name COLLATE NOCASE").fetchall()
    registered = "".join(
        f'<li><b>{escape(label)}</b>{(" · " + escape(value)) if value else ""}{dose_summary(doses)}'
        f'<a href="{CLAIM_ROUTE}?{urlencode(dict(referencia=label))}">Usar en carta de reclamación</a></li>'
        for label, value, doses in designs
    ) or "<li>Aún no hay diseños registrados.</li>"
    return f"""
<a class="back" href="/concreto">Volver a Concreto</a>

<section class="module mix-photo-section" aria-labelledby="mix-photo-title">
<h2 id="mix-photo-title">Crear diseño desde una foto</h2>
<div class="mix-photo-zone">
<div class="mix-photo-controls">
<label class="mix-photo-button">Tomar foto del diseño<input id="mix-camera" type="file" accept="image/*" capture="environment"></label>
<label class="mix-photo-button secondary">Elegir foto<input id="mix-gallery" type="file" accept="image/*"></label>
</div>
<img id="mix-photo-preview" class="evidence" alt="Vista previa del diseño" hidden>
<p id="mix-photo-status" role="status">Enfoca el nombre o código del diseño y la resistencia.</p>
</div>
</section><section class="module"><h2>Datos del diseño</h2>
{notice}
<form id="mix-design-form" class="sample-form" action="/concreto/disenos" method="post">
<input type="hidden" name="sesion" value="{escape(token, quote=True)}">
{design_code_fields(values)}
{dose_fields(values)}
<datalist id="mix-name-options"></datalist><datalist id="mix-strength-options"></datalist>
<div class="wide"><button type="submit">Guardar diseño de mezcla</button></div></form></section>
<section class="module"><h2>Diseños disponibles para el laboratorista</h2><ul>{registered}</ul></section>
{MIX_JS}
"""


CLAIM_TITLE = "Informe Técnico de Reclamación en Calidad"
CLAIM_ROUTE = "/concreto/reclamacion"
CLAIM_CURVES = {"sample":"Muestra seleccionada", "group":"Muestras del mismo diseño",
                "lab":"Histórico · registro independiente de la remisión", "labs":"Histórico · grupo independiente del diseño"}


def claim_case(identifier,reference=""):
    with connect(SAMPLES_DB) as db:
        row=db.execute("""SELECT sample_date,sample_time,remision,elemento,slump,observaciones,username,metadata,revision,photo
            FROM samples WHERE id=? AND deleted_at IS NULL""",(identifier,)).fetchone()
        if not row:
            raise ValueError("Selecciona un registro disponible.")
        meta=json.loads(row[7])
        design=db.execute("SELECT doses,resistance FROM concrete_designs WHERE name=? COLLATE BINARY",(reference or meta.get("mezcla",""),)).fetchone()
    if not design:
        raise ValueError("Elige un diseño guardado para comparar el cargue.")
    return row,meta,json.loads(design[0]),design[1]


def claim_unit(key):
    return "kg" if key in ("cemento","arena","grava","grava_fina") else "L"


def claim_page(token,selected,reference=""):
    with connect(SAMPLES_DB) as db:
        def claim_element(element,kind,columns,alpha,numeric,wall,level,beam):
            return element_identification(element,dict(tipo_elemento=kind,ejes_viga=beam,columna=columns or "",
                eje_alfabetico=alpha,eje_numerico=numeric,pantalla_codigo=wall,nivel_muestra=level))
        db.create_function("claim_element",8,claim_element)
        rows=db.execute("""SELECT id,sample_date,remision,claim_element(elemento,json_extract(metadata,'$.tipo_elemento'),
            json_extract(metadata,'$.columna'),json_extract(metadata,'$.eje_alfabetico'),json_extract(metadata,'$.eje_numerico'),
            json_extract(metadata,'$.pantalla_codigo'),json_extract(metadata,'$.nivel_muestra'),json_extract(metadata,'$.ejes_viga')),json_extract(metadata,'$.mezcla'),
            json_extract(metadata,'$.codigo_muestra') FROM samples WHERE deleted_at IS NULL
            ORDER BY sample_date DESC,id DESC""").fetchall()
        designs=db.execute("SELECT name,resistance,doses FROM concrete_designs ORDER BY name COLLATE NOCASE").fetchall()
    options=[(str(i)," · ".join(filter(None,(day,rem,code,element,design)))) for i,day,rem,element,design,code in rows]
    linked=next((r[4] for r in rows if str(r[0])==selected),"") or ""
    chosen=reference or linked
    choices=[(name,name+(" · "+strength if strength else "")) for name,strength,_ in designs]
    preview="".join(f'<div data-ref="{escape(name,quote=True)}" hidden><b>{escape(name)}</b>{dose_summary(doses) or " · Sin cantidades registradas"}</div>' for name,_,doses in designs)
    mapping=escape(json.dumps({str(r[0]):r[4] or "" for r in rows}),quote=True)
    top=f"""<a class="back" href="/concreto">Volver a Concreto</a>
    <form class="module sample-form" method="get" action="{CLAIM_ROUTE}">
    <label class="wide">01 · Seleccionar la muestra o remisión
    {select_options("id",options,selected,"Selecciona fecha, remisión y diseño")}</label>
    <label class="wide">Diseño guardado para la reclamación
    {select_options("referencia",choices,chosen,"Usar el diseño asociado a la remisión")}</label>
    <div class="sample-tip wide" id="ref-preview" data-links="{mapping}" hidden>{preview}</div>
    <button>Cargar información</button></form>
    <script>
    (()=>{{
      const box=document.getElementById('ref-preview'), form=box.closest('form');
      const id=form.elements.namedItem('id'), ref=form.elements.referencia, linked=JSON.parse(box.dataset.links);
      let manual={str(bool(reference)).lower()};
      function show(){{
        const key=ref.value || linked[id.value];
        box.hidden=true;
        for(const item of box.children){{
          item.hidden=item.dataset.ref!==key;
          if(!item.hidden)box.hidden=false;
        }}
      }}
      id.onchange=()=>{{if(!manual)ref.value=linked[id.value]||'';show()}};
      ref.onchange=()=>{{manual=!!ref.value;show()}};
      show();
    }})();
    </script>"""
    if not selected:
        return top+('' if options else '<p>Primero registra una muestra en Concreto.</p>')
    try:
        row,m,doses,resistance=claim_case(int(selected),chosen)
    except ValueError as err:
        return top+f'<p class="error">{escape(str(err))}</p>'
    def attr(key):
        return escape(m.get(key,"") or "",quote=True)
    items=[]
    for key,label in DOSIS.items():
        unit=claim_unit(key)
        dose=escape(doses.get(key,""),quote=True)
        items.append(f"""<section class="claim-material" data-dose="{dose}" data-key="{key}" data-unit="{unit}">
        <div><b>{label}</b><br>{dose or 'Sin dato'} {unit}/m³</div>
        <label>Cargado ({unit})<input inputmode="decimal" name="real_{key}" maxlength="16" placeholder="Sin lectura"></label>
        <label>Tolerancia ± (%)<input inputmode="decimal" name="tol_{key}" maxlength="8" placeholder="Opcional"></label>
        <output></output></section>""")
    shape=element_silhouette(m["tipo_elemento"]) if m.get("tipo_elemento") in CONCRETE_ELEMENTS else ""
    return top+f"""
    <style>
    .claim-material{{display:grid;grid-template-columns:1fr 1fr 1fr;gap:.75rem;align-items:center;border-bottom:1px solid #edc8a5;padding:1rem 0}}
    .claim-material output{{grid-column:1/-1;color:#773500;font-weight:600}}
    .claim-material input{{width:100%;min-width:0}}
    .claim-material label{{min-width:0;font-size:.88rem}}
    #ticket-img{{max-width:100%;max-height:65vh;object-fit:contain}}
    @media(max-width:650px){{.claim-material{{grid-template-columns:1fr 1fr}}.claim-material div{{grid-column:1/-1}}}}
    </style>
    <form id="claim" method="post" action="{CLAIM_ROUTE}">
    <input type="hidden" name="sesion" value="{escape(token,quote=True)}">
    <input type="hidden" name="referencia" value="{escape(chosen,quote=True)}">
    <input type="hidden" name="id" value="{selected}"><input type="hidden" name="revision" value="{row[8]}">
    <section class="module"><div style="float:right;width:76px;color:#ea6800">{shape}</div>
    <h2>{escape(chosen)} · {escape(row[2])}</h2>
    <p>Diseño de comparación · {escape(chosen)} · {escape(resistance or "Sin resistencia registrada")}</p>
    {('<p class="sample-tip">El diseño original de la muestra es '+(attr('mezcla') or 'sin asignar')+'. La comparación no modifica la muestra ni sus resultados.</p>') if chosen!=linked else ''}<p>{attr('cliente_muestra')} · {attr('obra')} · {row[0]} · {row[1]}</p>
    <p>{escape(element_identification(row[3],m))}</p>
    <h2>02 · Registro de cargue</h2>
    <p>Fotografía el comprobante completo, de frente y con las unidades visibles. Verifica las cantidades reales de la planta antes de generar el PDF.</p>
    <div class="mix-photo-controls"><label class="mix-photo-button">Tomar foto<input type="file" accept="image/*" capture="environment"></label>
    <label class="mix-photo-button secondary">Elegir foto<input type="file" accept="image/*"></label></div>
    <input type="hidden" name="ticket"><p id="ocr-status" role="status">Sin fotografía. También puedes transcribir el cargue.</p>
    <img id="ticket-img" hidden alt="Registro de cargue"><details hidden id="ocr-lines"><summary>Texto leído del comprobante</summary><pre style="white-space:pre-wrap"></pre></details>
    <div class="sample-form"><label>Volumen de este cargue (m³)<input name="volume" value="{attr('volumen')}" inputmode="decimal" required maxlength="16"></label>
    <label>Base de las cantidades del comprobante{select_options("basis",[("batch","Total del cargue"),("unit","Por m³")],"batch")}</label></div>
    </section><section class="module"><h2>03 · Diseño y cantidades reales</h2>
    <p>El valor bajo cada material corresponde al diseño por m³. Usa las tolerancias de la especificación del proyecto. Si las dejas en blanco se informa solo la diferencia.</p>
    {''.join(items)}</section>
    <section class="module sample-form"><h2 class="wide">04 · Evolución y concepto técnico</h2>
    <label class="wide">Fuente de la curva{select_options("scope",CLAIM_CURVES.items(),"sample")}</label>
    <label class="wide">Motivo de la reclamación<textarea name="reason" rows="2" maxlength="800" required></textarea></label>
    <label class="wide">Observaciones del responsable<textarea name="review" maxlength="1200" rows="3"></textarea></label>
    <label class="wide"><input type="checkbox" name="confirm" value="si" required style="width:auto;min-height:1rem"> Verifiqué la remisión, el volumen, las unidades y las cantidades contra el comprobante.</label>
    <p class="wide" id="claim-error" role="alert" style="color:#ad2800"></p>
    <button class="wide" type="submit">Generar informe técnico PDF</button></section></form>"""+CLAIM_ASSET


def claim_curve(m,rem,scope):
    design=m.get("mezcla") or "Sin diseño asignado"
    ages=STRENGTH_AGES
    series=[]
    traces=[]
    if scope in ("lab","labs"):
        for rec in strength_records(design):
            if scope=="lab" and (not rem or rec[3]!=rem):
                continue
            series.append({age:visible_strength_result(rec[5],rec[7],age) for age in ages})
            traces.append(f"{rec[2]} / {rec[3]} / {rec[4]}")
        if scope=="lab" and len(series)!=1:
            raise ValueError("No hay un único registro de Resistencias para esta remisión y diseño. Revisa la asociación o elige otra fuente.")
    else:
        samples=[m]
        if scope=="group":
            with connect(SAMPLES_DB) as db:
                samples=[json.loads(raw) for raw, in db.execute("""SELECT json_remove(metadata,'$.foto_extension','$.foto_aire','$.foto_temperatura') FROM samples WHERE deleted_at IS NULL
                    AND json_extract(metadata,'$.mezcla')=? ORDER BY sample_date,id""",(design,))]
        for sample in samples:
            values={}
            for age in (*SAMPLE_AGES,56):
                keys=sample_keys(age)
                if age==56 and not needs_witnesses(sample):
                    continue
                if all(sample.get(k) for k in keys):
                    values[age]=sum(Decimal(sample[k]) for k in keys)/len(keys)
            if values:
                series.append(values)
                traces.append(sample.get("codigo_muestra") or "Sin código")
    points=[]
    rows=[("Fuente", "", CLAIM_CURVES[scope]+" · "+design)]
    for age in ages:
        values=[v[age] for v in series if v.get(age) is not None]
        if values:
            mean=sum(values)/len(values)
            points.append((age,mean))
            rows.append((f"{age} días","",f"{mean:.3f} MPa · {len(values)} registro(s)"))
    if not points and scope!="sample":
        raise ValueError("No hay ensayos completos para esta curva. Revisa la fuente seleccionada.")
    if traces:
        rows.append(("Series incluidas",""," · ".join(traces)))
    if scope in ("group","labs"):
        rows.append(("Alcance","","Promedios por edad de todas las series disponibles del diseño. La composición del grupo puede variar entre edades."))
    return points,rows


def claim_report(form,user):
    def get(k):
        return form.get(k,[""])[0].strip()
    if not fullmatch("[0-9]{1,18}",get("id")) or get("confirm")!="si" or get("scope") not in CLAIM_CURVES:
        raise ValueError("Selecciona la muestra y la curva, y confirma los datos del cargue.")
    row,m,doses,resistance=claim_case(int(get("id")),get("referencia"))
    reference=get("referencia") or m.get("mezcla","")
    date_,hour,rem,element,reading,notes,author,_,revision,photo=row
    if get("revision")!=str(revision):
        raise ValueError("El registro cambió. Vuelve a cargar la muestra.")
    if not get("reason") or len(get("reason"))>800 or len(get("review"))>1200:
        raise ValueError("Revisa el motivo y las observaciones de la reclamación.")
    def num(k):
        raw=get(k).replace(",",".")
        if not raw:return None
        if not fullmatch(r"[0-9]{1,9}(?:[.][0-9]{1,6})?",raw):
            raise ValueError("Revisa las cantidades y tolerancias. Usa números positivos o cero, sin separador de miles.")
        return Decimal(raw)
    vol=num("volume")
    if not vol or get("basis") not in ("unit","batch"):
        raise ValueError("Indica el volumen positivo del cargue y su base.")
    if not m.get("mezcla") and get("scope")!="sample":
        raise ValueError("La muestra no tiene diseño asociado. Selecciona la curva individual de la muestra.")
    points,curve=claim_curve(m,rem,get("scope"))
    target=Decimal(m["fc_mpa"]) if m.get("fc_mpa") else None
    trace=[("Cliente / obra",""," · ".join(filter(None,(m.get("cliente_muestra"),m.get("obra")))) or "Sin consignar"),
           ("Remisión / muestra",""," · ".join(dict.fromkeys((rem,m.get("codigo_muestra") or "Sin código")))),
           ("Fundida","",f"{date_} · {hour} · Registró {author}"),
           ("Nombre de la muestra","",element_identification(element,m)),
           ("Diseño de la muestra","",(m.get("mezcla") or "Sin asignar")+" · "+(f"{target} MPa" if target else m.get("resistencia") or "Sin resistencia registrada")),
           ("Diseño de comparación","",reference+" · "+(resistance or "Sin resistencia registrada")),
           ("Cargue evaluado","",f"{vol} m³ · "+("Valores por m³" if get("basis")=="unit" else "Totales de planta")),
           ("Motivo","",get("reason"))]
    items=[];outside=[];missing=[];unrated=[];done=0
    for k,label in DOSIS.items():
        unit=claim_unit(k)
        dose=Decimal(doses[k]) if doses.get(k) else None
        actual=num("real_"+k);tol=num("tol_"+k)
        if actual is not None and get("basis")=="unit":actual*=vol
        text=f"{dose} {unit}/m³" if dose is not None else "Sin dosificación teórica"
        if dose is not None:text+=f" · Previsto {dose*vol:f} {unit}"
        if actual is not None:text+=f" · Real {actual:f} {unit}"
        if dose is None or actual is None:
            missing.append(label);text+=" · Comparación pendiente"
        else:
            done+=1
            expected=dose*vol;diff=actual-expected
            text+=f" · Diferencia {diff:+f} {unit}"
            if expected:
                text+=f" ({diff*100/expected:+.2f} %)"
            if tol is None or not expected:
                unrated.append(label)
                text+=" · Sin evaluación porcentual de tolerancia"
            else:
                failed=abs(diff)*100>tol*expected
                if failed:outside.append(label)
                text+=f" · ±{tol} % · "+("Fuera de tolerancia" if failed else "Dentro de tolerancia")
        items.append((label,"",text))
    if not done:raise ValueError("Ingresa al menos una cantidad real que tenga dosificación en el diseño.")
    finding=f"Para {vol} m³ se compararon {done} de 6 materiales con el diseño {reference}."
    if outside:finding+=" Superan las tolerancias consignadas: "+", ".join(outside)+". Verificar pesajes, calibración y ajustes de humedad documentados."
    elif done>len(unrated):finding+=" Los componentes evaluados con tolerancia están dentro de los límites consignados."
    if missing:finding+=" Faltan datos para "+", ".join(missing)+"."
    if unrated:finding+=" Sin dictamen de tolerancia para "+", ".join(unrated)+"."
    results=[("Concreto fresco","",engineering_criterion(reading,m))]
    if norm_summary(m):results.append(("Normas consignadas","",norm_summary(m)))
    results.extend((label,"",v) for label,v in additional_test_results(m))
    for key,label in (("lote","Lote"),("vehiculo_descarga","Descarga"),("hora_muestreo","Hora de muestreo"),("fluidez_observada","Fluidez"),("aspecto_observado","Aspecto"),("volumen","Volumen registrado (m³)"),("cementante_kg_m3","Cemento registrado (kg/m³)"),("especimenes","Especímenes")):
        if m.get(key):results.append((label,"",m[key]))
    if notes:results.append(("Novedades","",notes))
    if m.get("correcciones_realizadas"):
        results.append(("Correcciones registradas",""," ".join(CORRECTION_ACTIONS[k] for k in m["correcciones_realizadas"] if k in CORRECTION_ACTIONS)))
        results.append(("Soporte",""," · ".join(filter(None,(m.get("soporte_correccion"),m.get("correcciones_usuario"),m.get("correcciones_fecha"))))))
    if m.get("diametro_1") and m.get("diametro_2"):
        results.append(("Diámetros","",extension_calculation(reading,m)))
    for key,label in (("punto_muestreo","Muestreo"),("proveedor","Planta"),("clima","Clima"),("cantidad_muestras","Cantidad"),("otros_resultados","Otros ensayos"),("concepto_nota","Concepto registrado")):
        if m.get(key):results.append((label,"",m[key]))
    for age in SAMPLE_AGES:
        rate=sample_percent(m,age)
        if rate is not None:results.append((f"Resistencia a {age} días","",f"{rate} % de la resistencia de diseño"))
    if sample_total(m) is not None:
        results.append(("Indicador de seguimiento","",f"Resultado de seguimiento: {sample_total(m)} %. Si se completaron los testigos de 56 días, corresponde a su promedio. No sustituye la evaluación por edad."))
    for age in (*SAMPLE_AGES,56):
        keys=sample_keys(age)
        if age==56 and not needs_witnesses(m):continue
        if any(m.get(k) for k in keys):
            results.append((f"Cilindros a {age} días",""," / ".join(m.get(k) or "Pendiente" for k in keys)+" MPa"))
    concept=[("Dosificación","",finding)]
    if reference!=m.get("mezcla"):
        concept.append(("Diseño de referencia","","La fórmula de comparación difiere de la asignación original de la muestra. Verificar su aplicabilidad antes de atribuir diferencias al cargue. La curva conserva la fuente original."))
    if doses.get("cemento") and m.get("cementante_kg_m3") and Decimal(doses["cemento"])!=Decimal(m["cementante_kg_m3"].replace(",",".")):
        concept.append(("Verificar trazabilidad","","La cantidad de cementante declarada en la muestra difiere del cemento del diseño. Revisar composición y versión de la fórmula antes de atribuir una desviación al cargue."))
    if not get("ticket"):
        concept.append(("Soporte documental","","Cantidades transcritas sin fotografía adjunta. Verificar contra el registro original de la planta."))
    if points:
        age,val=points[-1]
        last=f"{CLAIM_CURVES[get('scope')]} · Último promedio a {age} días: {val:.3f} MPa."
        if target and get("scope") in ("sample","lab"):last+=f" Equivale al {val*100/target:.1f} % de la resistencia de diseño de la muestra."
        for (a,x),(b,y) in zip(points,points[1:]):
            if y<x:last+=f" Descenso de {x-y:.3f} MPa entre {a} y {b} días."
        concept.append(("Evolución","",last))
    else:concept.append(("Evolución","","Pendiente de resultados completos de resistencia."))
    concept.extend(("Seguimiento de muestra","",msg) for msg in sample_alerts(m))
    concept.append(("Alcance","","Contraste documental con las cantidades confirmadas por el responsable. Una diferencia de cargue por sí sola no establece causa, responsabilidad ni aceptación estructural. Contrastar con el comprobante original y las condiciones de muestreo, curado y ensayo."))
    if get("review"):concept.append(("Revisión técnica","",get("review")))
    sections=[("01 · Identificación de la reclamación",trace),("02 · Diseño y conciliación del cargue",items),
              ("03 · Resultados de la muestra",results),("04 · Curva de resistencia",curve),("05 · Concepto técnico",concept)]
    cards={}
    if get("ticket"):
        ticket=checked_evidence_photo("foto",get("ticket"))
        cards["Registro de cargue"]=[("Comprobante de planta",pdf_jpeg(ticket),None)]
        sections.append(("Registro de cargue",[]))
    evidence=[(label,pdf_jpeg(src),None) for _,label,src in sample_photos(photo,m) if src and pdf_jpeg(src)]
    if evidence:
        cards["Evidencias de la muestra"]=evidence
        sections.append(("Evidencias de la muestra",[]))
    sig=admin_report_signature(user)
    return checklist_pdf(f"{rem} · {date_}",None,sections,cards=cards,executive=True,claim=True,
                         signature_image=pdf_jpeg(sig) if sig else None,diagrams={sections[0][0]:m},
                         resistance_chart=(points,max([28]+[a for a,v in points]),target))


CLAIM_JS = r"""<script>
(()=>{
 const picker=document.getElementById('ref-preview').closest('form');
 picker.addEventListener('change',()=>{
   document.querySelector('#claim button[type=submit]').disabled=true;picker.dataset.changed='1';
   document.getElementById('claim-error').textContent='Pulsa Cargar información para aplicar la nueva selección.';
 });
 const f=document.getElementById('claim'), el=k=>f.elements.namedItem(k), status=document.getElementById('ocr-status');
 const button=f.querySelector('button'), error=document.getElementById('claim-error'), img=document.getElementById('ticket-img');
 const rows=[...f.querySelectorAll('[data-dose]')];
 let library,version=0;
""" + COMPACT_SCRIPT + LOAD_OCR + r"""
 function parseTicket(text){
  const names={cemento:/\bcemento\b/,arena:/\barena\b/,grava:/\b(grava|gravilla|triturado)\b/,agua:/\bagua\b/,adiflow:/\badiflow\s*h?\s*264\b/,adicontrol:/\badicontrol\s*142\b/};
  const found={};
  let realIndex=-1;
  for(const line of text.toLowerCase().split(/\r?\n/)){
    const header=line.match(/te[oó]ric[oa]|objetivo|programad[oa]|real|cargad[oa]|pesad[oa]|diferencia|error/g)||[];
    if(header.length>=2 && !/\d/.test(line)){
      realIndex=header.findIndex(t=>/real|cargad|pesad/.test(t));
      continue;
    }
    const keys=Object.keys(names).filter(k=>names[k].test(line));
    if(keys.length!==1 || /te[oó]ric|objetivo|programad|humedad|correcci|%/.test(line) && !/real|cargad|pesad/.test(line))continue;
    const k=keys[0],tail=line.split(names[k]).pop().split(/real|cargad[oa]|pesad[oa]/).pop();
    if(/\bt\b|\bton|\bml\b|\bg\b|[+-]\s*\d/.test(tail))continue;
    if(['cemento','arena','grava'].includes(k)?/\blitros?|\bl\b/.test(tail):/kg/.test(tail))continue;
    const values=tail.replace(/m[³3]/g,'').match(/\d+(?:[.,]\d+)?/g)||[];
    if(values.length>1 && realIndex>=0 && realIndex<values.length)values.splice(0,values.length,values[realIndex]);
    if(values.length!==1 || /^\d{1,3}[.,]\d{3}$/.test(values[0]) && !values[0].startsWith('0'))continue;
    found[k]=k in found?'':values[0].replace(',','.');
  }
  return found;
 }
 function compare(){
  const num=input=>input.value.trim()?Number(input.value.replace(',','.')):NaN;
  const vol=num(el('volume')), unit=el('basis').value==='unit';
  for(const row of rows){
    const {key,dose,unit:u}=row.dataset, output=row.querySelector('output'), real=el('real_'+key);
    real.parentElement.firstChild.textContent='Cargado ('+u+(unit?'/m³':'')+')';
    const target=Number(dose)*vol, actual=num(real)*(unit?vol:1), delta=actual-target, tol=num(el('tol_'+key));
    output.style.color='';
    if(!dose || !(vol>0)){output.textContent=dose?'Indica el volumen del cargue.':'Sin valor teórico en el diseño.';continue}
    const fmt=x=>x.toLocaleString('es-CO',{maximumFractionDigits:6});
    output.textContent='Previsto '+fmt(target)+' '+u;
    if(!(actual>=0))continue;
    output.textContent+=' · Real '+fmt(actual)+' '+u+' · Diferencia '+(delta>0?'+':'')+fmt(delta)+' '+u;
    if(target>0){
      output.textContent+=' ('+fmt(100*delta/target)+' %)';
      if(tol>=0){
        const bad=Math.abs(delta)*100>tol*target+1e-9;
        output.textContent+=bad?' · Fuera de tolerancia':' · Dentro de tolerancia';
        output.style.color=bad?'#ad2100':'#006739';
      }
    }
  }
 }
 f.addEventListener('input',e=>{if(e.target!==el('confirm'))el('confirm').checked=false;compare()});
 compare();
 for(const input of f.querySelectorAll('[type=file]'))input.onchange=async()=>{
  const file=input.files[0];if(!file)return;
  const current=++version;let worker;
  el('confirm').checked=false;button.disabled=true;img.hidden=true;el('ticket').value='';
  const details=document.getElementById('ocr-lines');details.hidden=true;
  for(const row of rows)el('real_'+row.dataset.key).value='';
  compare();status.textContent='Preparando comprobante…';
  try{
    const photo=await compactEvidence(file,245760);
    if(current!==version)return;
    el('ticket').value=photo.data;img.src=photo.data;img.hidden=false;status.textContent='Leyendo los materiales…';
    const api=await loadOCR();
    worker=await api.createWorker('spa',1);
    const {data}=await worker.recognize(file);
    if(current!==version)return;
    details.hidden=false;details.querySelector('pre').textContent=data.text;
    const detected=parseTicket(data.text);let count=0;
    for(const [k,v] of Object.entries(detected)){
      if(v&&!el('real_'+k).value){el('real_'+k).value=v;count++}
    }
    el('confirm').checked=false;
    status.textContent=count+' de 6 cantidades sugeridas. Revisa especialmente decimales, unidades y columnas. Completa los valores faltantes.';
    compare();
  }catch(e){if(current===version)status.textContent=el('ticket').value?'Lectura automática no disponible. Transcribe las cantidades de la foto.':'No se pudo adjuntar la fotografía. Selecciona otra.'}
  finally{if(current===version)button.disabled=!!picker.dataset.changed;if(worker)worker.terminate()}
 };
 f.onsubmit=async e=>{
  e.preventDefault();error.textContent='Generando informe…';button.disabled=true;
  try{
    const res=await fetch(f.action,{method:'POST',body:new URLSearchParams(new FormData(f))});
    if(!res.ok || !res.headers.get('Content-Type')?.includes('application/pdf')){
      error.textContent=res.status===400&&res.headers.get('Content-Type')?.startsWith('text/plain')?await res.text():'No se pudo generar el informe. Verifica la sesión.';return;
    }
    const url=URL.createObjectURL(await res.blob()), a=document.createElement('a');
    a.href=url;a.download='Reclamacion-'+el('id').value+'.pdf';a.textContent='Descargar informe PDF';
    error.replaceChildren(a);a.click();
  }catch{error.textContent='No se pudo descargar el PDF. Revisa la conexión.'}finally{button.disabled=false}
 };
})();
</script>
"""

# The numbers below are report reference values, not a contractual specification.
# ACI 301-20 / ACI 305.1-14: 35 °C at discharge for general hot-weather work.
# The 30 °C alert and 10 °C cold screening are conservative internal review triggers.
FUNDIDA_TEMP_LIMIT = Decimal("35")
FUNDIDA_TEMP_WARNING = Decimal("30")
FUNDIDA_TEMP_COLD_REVIEW = Decimal("10")
TEMP_COLORS = {"Cumple referencia máxima": "0.05 0.44 0.24",
               "Alerta preventiva": "0.65 0.35 0.02",
               "No cumple referencia máxima": "0.73 0.06 0.11",
               "Sin lectura válida": "0.24 0.30 0.37"}


def temperature_assessment(meta):
    raw = meta.get("temperatura_concreto")
    if raw is None or str(raw).strip() == "":
        if not meta.get("foto_temperatura"):
            return None
        return ("Sin lectura válida", "Sin lectura numérica",
                "Hay evidencia fotográfica, pero no un valor registrado. Transcribir y verificar la lectura original antes de clasificarla.", None)
    try:
        value = Decimal(str(raw).replace(",", "."))
        if not value.is_finite():
            raise InvalidOperation
    except (InvalidOperation, ValueError):
        return ("Sin lectura válida", str(raw),
                "El valor consignado no permite una evaluación numérica. Verificar con el registro original.", None)
    shown = f"{value:.1f} °C"
    margin = FUNDIDA_TEMP_LIMIT-value
    if value > FUNDIDA_TEMP_LIMIT:
        status = "No cumple referencia máxima"
        meaning = (f"Supera en {-margin:.1f} °C el máximo de referencia de 35 °C. "
                   "La mayor velocidad de hidratación puede reducir el tiempo de colocación y favorecer pérdida de consistencia, secado superficial y juntas frías. "
                   "Escalar al responsable técnico y verificar la especificación de obra, validez de la lectura y medidas de control antes de decidir la aceptación.")
    elif value >= FUNDIDA_TEMP_WARNING:
        status = "Alerta preventiva"
        meaning = (f"Cumple el máximo térmico de referencia (35 °C); margen {margin:.1f} °C. Alcanza el umbral preventivo interno de 30 °C. "
                   "Controlar tiempo de mezclado/descarga, pérdida de consistencia y evaporación; planificar protección y curado oportuno. "
                   "La decisión depende de la especificación y las condiciones reales.")
    elif value < FUNDIDA_TEMP_COLD_REVIEW:
        status = "Alerta preventiva"
        meaning = (f"Cumple el máximo de referencia de 35 °C, pero es inferior al umbral interno de revisión por frío de 10 °C. "
                   "Verificar el mínimo correspondiente al elemento y plan de protección; la baja temperatura puede retardar la hidratación. "
                   "No se clasifica como rechazo sin criterio particular.")
    else:
        status = "Cumple referencia máxima"
        meaning = (f"Cumple el máximo de referencia de 35 °C; margen {margin:.1f} °C, sin activar las alertas internas. "
                   "Mantener control de colocación, exposición y curado. La lectura corresponde al momento del ensayo y no acredita la temperatura posterior.")
    return status, shown, meaning, value


def daily_assessment(reading, meta):
    metric, unit = measurement_settings(meta)[:2]
    value = measurement_value(reading, meta)
    cls = concrete_comparison(reading, meta)
    expansion = measurement_method(meta) == "expansion"
    noun = "La extensión" if expansion else "El asentamiento"
    base = f"{noun} obtenido fue de {value:.2f} {unit}. "
    if cls == "Sin criterio comparable":
        return (base + "No se dispone de un intervalo de aceptación comparable en este registro. "
                "El dato constituye una medición de campo, pero la conformidad queda indeterminada hasta contrastarlo con la ficha de mezcla y la especificación aprobada.")
    target, tol = (measurement_value(meta[k],meta) for k in ("objetivo","tolerancia"))
    low, high = max(Decimal(0),target-tol),target+tol
    delta = value-target
    base += (f"El objetivo consignado es {target:.2f} {unit}, con tolerancia de ±{tol:.2f} {unit} "
             f"e intervalo inclusivo de {low:.2f} a {high:.2f} {unit}; la desviación respecto del objetivo es {delta:+.2f} {unit}. ")
    if low<=value<=high:
        margin = min(value-low,high-value)
        base += "El resultado es conforme con el criterio numérico registrado. "
        if margin == 0:
            base += "Coincide con un límite de aceptación, por lo cual no existe margen en esa dirección y amerita vigilancia de la variabilidad del proceso. "
        else:
            base += f"El margen al límite más próximo es {margin:.2f} {unit}. "
    elif value<low:
        base += (f"El resultado se aparta {low-value:.2f} {unit} por debajo del límite inferior y no cumple numéricamente. "
                 + ("Esta reducción del flujo puede afectar la capacidad de llenado; debe contrastarse con las condiciones de colocación y estabilidad de la mezcla. " if expansion else
                    "La disminución de movilidad puede aumentar la dificultad de transporte, colocación y compactación, particularmente en zonas con congestión de refuerzo; el riesgo de vacíos debe verificarse, no presumirse. "))
    else:
        base += (f"El resultado excede {value-high:.2f} {unit} el límite superior y no cumple numéricamente. "
                 "La movilidad superior a la prevista exige revisar cohesión, segregación, exudación y la dosificación efectiva; la magnitud del ensayo por sí sola no identifica la causa ni demuestra una adición de agua.")
    if fundida_field_finding(meta):
        base += " Se registró una incidencia visual o de ejecución; verificar la representatividad y validez del ensayo antes de utilizar el valor como evidencia de conformidad."
    return base


def fundida_integrated_assessment(reading, meta):
    """Evidence-led assessment; never write an approval or rejection decision."""
    state = concrete_comparison(reading, meta)
    thermal = temperature_assessment(meta)
    field = bool(fundida_field_finding(meta))
    temp_state = thermal[0] if thermal else ""
    value = thermal[3] if thermal else None
    statements = []
    if value is not None and value >= FUNDIDA_TEMP_WARNING:
        if state=="Fuera del intervalo":
            target, tol = (measurement_value(meta[k],meta) for k in ("objetivo","tolerancia"))
            measured = measurement_value(reading,meta)
            if measured < max(Decimal(0),target-tol):
                statements.append("La temperatura elevada y la movilidad inferior al intervalo coexisten en el registro. Es técnicamente razonable investigar pérdida de consistencia durante la operación, pero no establecer causalidad sin conocer tiempo transcurrido, condiciones ambientales y dosificación efectiva.")
            else:
                statements.append("La temperatura elevada coexiste con una movilidad superior al intervalo. La combinación no permite deducir la cantidad de agua ni el desempeño del aditivo; revisar la dosificación y la estabilidad como hipótesis independientes.")
        else:
            statements.append("La lectura térmica demanda vigilancia del tiempo disponible de operación y de la evolución de la consistencia. El resultado puntual de movilidad no demuestra que esta se conserve hasta el final de la colocación.")
    if state=="Fuera del intervalo" or temp_state=="No cumple referencia máxima":
        label="Concepto integrado · Desviación por revisar"
        statements.append("Existe al menos una desviación respecto del criterio de consistencia registrado o del máximo térmico de referencia. Conciliar la remisión, validar la especificación contractual y documentar la disposición adoptada por el responsable facultado; no se emite aceptación ni rechazo automático.")
    elif state=="Sin criterio comparable" or temp_state=="Sin lectura válida" or field:
        label="Concepto integrado · Verificación pendiente"
        statements.append("La información disponible no permite cerrar la revisión técnica sin verificar el criterio, la lectura o la incidencia documentada. Vincular la evidencia y, cuando corresponda, la repetición válida al mismo registro.")
    elif temp_state=="Alerta preventiva":
        label="Concepto integrado · Vigilancia preventiva"
        statements.append("La consistencia cumple numéricamente su criterio registrado, pero la condición térmica activa vigilancia preventiva. Mantener la trazabilidad de la remisión y verificar las condiciones de colocación, protección y curado.")
    else:
        label="Concepto integrado · Control numérico conforme"
        statements.append("La consistencia satisface el intervalo registrado" + (" y la lectura térmica no activa alertas de referencia" if thermal else "") +
                          ". El concepto se limita a los ensayos documentados y no constituye autorización de colocación, aceptación estructural ni certificación de resistencia.")
    if field and state=="Fuera del intervalo":
        statements.append("La incidencia de campo también debe resolverse de forma independiente de la desviación numérica.")
    return label," ".join(statements)


def fundida_report(day, issued_by="", origin=PUBLIC_ORIGIN):
    with connect(SAMPLES_DB) as db:
        records = db.execute("""
            SELECT id, sample_time, remision, elemento, slump, observaciones, photo, username, metadata
            FROM samples WHERE sample_date = ? AND deleted_at IS NULL ORDER BY time(sample_time), id
        """, (day,)).fetchall()
    if not records:
        return None
    entries = [(row[:-1], json.loads(row[-1])) for row in records]
    ratings = [concrete_comparison(row[4], metadata) for row, metadata in entries]
    thermal = [temperature_assessment(meta) for _, meta in entries]
    thermal_valid = [item for item in thermal if item and item[3] is not None]
    thermal_counts = {state: sum(item[0] == state for item in thermal_valid) for state in TEMP_COLORS}
    thermal_missing = sum(item is not None and item[3] is None for item in thermal)
    thermal_fail = thermal_counts["No cumple referencia máxima"]
    thermal_alert = thermal_counts["Alerta preventiva"]
    readings = {}
    for row, metadata in entries:
        readings.setdefault(measurement_method(metadata), []).append(measurement_value(row[4], metadata))
    sample_total = sum(concrete_record_type(meta) == "Asentamiento y muestra" for _, meta in entries)
    projects = sorted({meta["obra"] for _, meta in entries if meta.get("obra")}, key=str.casefold)
    references = sorted({part for _, meta in entries for part in norm_summary(meta).split(" | ") if part})
    first, last = records[0][1], records[-1][1]
    place = " en " + ", ".join(projects) if projects else ""
    period = f"a las {first}" if first == last else f"entre las {first} y las {last}"
    scope = "Se registró una medición de concreto fresco" if len(entries)==1 else f"Se registraron {len(entries)} mediciones de concreto fresco"
    scope += f"{place} {period}. "
    scope += ("Se documentó el moldeo de muestras en un registro." if sample_total==1 else
              f"Se documentó el moldeo de muestras en {sample_total} registros." if sample_total else
              "No se registró el moldeo de muestras.")
    for method, values in readings.items():
        metric, unit = MEASUREMENT_SETTINGS[method][:2]
        result = (f"{min(values):.2f} {unit}" if min(values)==max(values) else
                  f"entre {min(values):.2f} y {max(values):.2f} {unit}")
        scope += f" El valor de {metric.lower()} fue de {result}." if min(values)==max(values) else f" Los valores de {metric.lower()} se ubicaron {result}."
    summary = [("Jornada", "", scope)]
    if references:
        summary.append(("Normas registradas", "", " ".join(part.rstrip(".") + "." for part in references)))
    groups = {}
    for entry in entries:
        groups.setdefault(fundida_sector_key(*entry), []).append(entry)
    summary.append(("Objeto de la evaluación", "", "El informe documenta y analiza los ensayos de concreto fresco vinculados a cada remisión, elemento y eje, con el fin de identificar desviaciones, valorar sus implicaciones para la ejecución y sustentar las decisiones de control de calidad. No certifica la resistencia ni la aceptación estructural."))
    inside = ratings.count("Dentro del intervalo")
    outside = ratings.count("Fuera del intervalo")
    missing = ratings.count("Sin criterio comparable")
    compared = inside+outside
    summary.append(("Desempeño de consistencia", "",
                    f"De {len(entries)} mediciones, {inside} satisfacen el intervalo numérico registrado, {outside} presentan desviaciones y {missing} carecen de criterio comparable. "
                    + (f"La conformidad numérica entre las {compared} lecturas comparables es {100*inside/compared:.1f} %. " if compared else "")
                    + "El indicador tiene carácter descriptivo: un resultado favorable no compensa una desviación de otra remisión."))
    if thermal_valid:
        temperatures = [item[3] for item in thermal_valid]
        summary.append(("Control térmico", "",
            f"{len(thermal_valid)} de {len(entries)} registros con temperatura numérica; intervalo observado {min(temperatures):.1f} a {max(temperatures):.1f} °C. "
            f"Cumple referencia máxima sin alerta interna: {thermal_counts['Cumple referencia máxima']}; alerta preventiva: {thermal_alert}; supera 35 °C: {thermal_fail}. "
            f"Lecturas sin dato válido: {thermal_missing}."))
    elif thermal_missing:
        summary.append(("Control térmico", "", f"{thermal_missing} registros con evidencia o datos no evaluables. No es posible emitir comparación térmica numérica."))
    photo_count = sum(any(source for _, _, source in sample_photos(row[6], meta))
                      for row, meta in entries)
    field_count = sum(bool(fundida_field_finding(meta)) for _, meta in entries)
    traceability_missing = sum(not row[2] or not meta.get("mezcla") or not
                               any(meta.get(key) for key in SAMPLE_LOCATION_FIELDS)
                               for row, meta in entries)
    coverage = (inside + outside) * 100 / len(entries)
    summary.append(("Cobertura de la evaluación", "", f"{coverage:.0f} % de las lecturas contaron con objetivo y tolerancia comparables. "
                    f"{photo_count} de {len(entries)} registros tienen evidencia fotográfica consignada. "
                    f"Registros con remisión, diseño o localización pendiente: {traceability_missing}."))
    priorities = []
    for count, label in ((outside, "desviaciones del intervalo"), (field_count, "incidencias de campo"),
                         (missing, "resultados sin criterio comparable"), (thermal_fail, "lecturas por encima de 35 °C"),
                         (thermal_alert, "alertas térmicas preventivas"), (thermal_missing, "lecturas térmicas pendientes")):
        if count:
            priorities.append(f"{label.capitalize()}: {count}.")
    summary.append(("Prioridades para dirección de obra", "", " ".join(priorities) or
                    "No se identificaron desviaciones, incidencias clasificadas ni lecturas pendientes de comparación."))
    sections = [
        ("01 · Resumen ejecutivo de la fundida", summary),
        ("02 · Alcance y método de evaluación", [
            ("Criterio de consistencia", "", "La lectura individual se contrasta con el objetivo y la tolerancia de la mezcla consignados, sin combinar unidades ni métodos. El asentamiento por cono se interpreta bajo el alcance de NTC 396 / ASTM C143; caracteriza la consistencia del concreto plástico. El flujo libre de mezclas autocompactantes se analiza según NTC 5222 / ASTM C1611, cuando corresponda. La extensión no demuestra por sí sola capacidad de paso o estabilidad. En ambos métodos, la geometría observada, representatividad de la muestra, equipo y ejecución condicionan la validez del ensayo."),
            ("Alcance metrológico y documental", "", "La fotografía respalda la lectura y localización consignadas, pero no sustituye la verificación del procedimiento, calibración o trazabilidad de la muestra. El ensayo de consistencia de campo no establece por sí solo la relación agua/cemento ni la resistencia a compresión. La resistencia indicada corresponde al diseño registrado. La evaluación del aire y otros ensayos requiere sus criterios particulares de aceptación."),
            *([("Temperatura y control en clima cálido", "", "NTC 3357 / ASTM C1064: medición puntual de temperatura. ACI 301-20 y ACI 305.1-14: 35 °C como máximo de referencia a la descarga para concreto de aplicación general en clima cálido (no concreto masivo). NSR-10 C.5.12 y C.5.13: controlar condiciones de producción, colocación, protección y curado. Alertas internas propuestas: desde 30 °C y por debajo de 10 °C; no son límites normativos. Prevalece la especificación aprobada del proyecto y el momento de ensayo debe verificarse.")] if any(thermal) else []),
        ]),
    ]
    cards = {}
    card_statuses = {}
    previous = {}
    diagrams = {}
    sector_numbers = {key: n for n, key in enumerate(groups, 1)}
    sector_rows = []
    for sector, ((project, element, area), group) in enumerate(groups.items(), 1):
        location = " · ".join(filter(None, (project, element, area)))
        details = sector_control_rows(group)
        sector_rows.append((f"Sector {sector:02d} · {location}", "", " ".join(value for _,_,value in details)))
    sections.append(("03 · Comportamiento de la producción por sector", sector_rows))
    for row, metadata in entries:
        sector = sector_numbers[fundida_sector_key(row, metadata)]
        identifier, hour, remision, element, reading, notes, photo, username = row
        metric, unit, _, _ = measurement_settings(metadata)
        title = f"Registro {identifier:05d} · {display_co(hour)} · Sector {sector:02d}"
        diagram_meta = dict(metadata)
        if not diagram_meta.get("tipo_elemento"):
            diagram_meta["tipo_elemento"] = next((key for key, (label, _) in CONCRETE_ELEMENTS.items()
                                                     if element.casefold() == label.casefold()), "otro")
        diagrams[title] = diagram_meta
        classification = concrete_comparison(reading, metadata)
        card_statuses[title] = (classification, metric, measured_label(reading, metadata), metadata.get("marca_foto") or {
            f"Extensión · Diámetro {i}": (metadata.get(f"linea{i}"),diameter_label(metadata,i)) for i in (1,2)})
        concrete_type = CONCRETE_TYPES.get(metadata.get("tipo_concreto"), (metadata.get("tipo_concreto") or "", ""))[0]
        axes = [metadata[key] for key in ("eje_alfabetico", "eje_numerico") if metadata.get(key)]
        if metadata.get("ejes_viga"):
            axes = [metadata["ejes_viga"]]
        if metadata.get("columna"):
            axes.append(metadata["columna"])
        if metadata.get("pantalla_codigo"):
            axes.append("Pantalla " + metadata["pantalla_codigo"])
        if metadata.get("nivel_muestra"):
            axes.append("Nivel " + metadata["nivel_muestra"])
        # Use the resistance snapshotted in this record, never today's mix design.
        resistance = metadata.get("resistencia") or ""
        if not resistance and metadata.get("fc_mpa"):
            resistance = str(metadata["fc_mpa"]) + " MPa"
        rows = [
            ("Identificación del elemento", "", element or "Sin identificar"),
            ("Ejes y localización", "", " / ".join(axes) or "Sin ejes consignados"),
            ("Tipo de concreto", "", concrete_type or "Sin tipo consignado"),
            ("Resistencia de diseño", "", resistance or "No consignada en el registro"),
            ("Código del diseño", "", metadata.get("mezcla") or "Sin diseño consignado"),
            ("Remisión", "", remision or "Sin remisión consignada"),
        ]
        additional_identity = (
            ("Cliente", metadata.get("cliente")), ("Obra", metadata.get("obra")),
            ("Frente", metadata.get("frente")), ("Bache", metadata.get("lote")),
            ("Descarga", metadata.get("vehiculo_descarga")), ("Volumen (m³)", metadata.get("volumen")),
            ("Punto de muestreo", metadata.get("punto_muestreo")), ("Hora de muestreo", metadata.get("hora_muestreo")),
        )
        details = " · ".join(f"{label}: {value}" for label,value in additional_identity if value)
        if details:
            rows.append(("Trazabilidad de la mezcla", "", details))
        if calculation := extension_calculation(reading, metadata):
            rows.append(("Determinación de la extensión", "", f"Diámetros consignados y promedio de la lectura: {calculation}. La observación visual de la estabilidad y los requisitos de paso deben valorarse por separado cuando correspondan."))
        if metadata.get("lectura_verificada") == "si" and metadata.get("escala_mm") in TAPE_MARKS:
            rows.append(("Método de lectura", "", "Estimación confirmada en campo. Referencia del flexómetro de "
                         + TAPE_MARKS[metadata["escala_mm"]] + "."))
        criterion = daily_assessment(reading, metadata)
        rows.append(("Concepto técnico de consistencia", "", criterion))
        temp = temperature_assessment(metadata)
        if temp:
            temp_state, temp_shown, temp_concept, _ = temp
            rows.append(("Análisis térmico · " + temp_state, "", "La temperatura consignada fue " + temp_shown + ". " + temp_concept if temp[3] is not None else temp_shown + ". " + temp_concept))
        tests = [(label, value) for label,value in additional_test_results(metadata)
                 if label != "Temperatura del concreto (°C)"]
        if tests:
            rows.extend((label, "", str(value)) for label, value in tests)
        if classification == "Fuera del intervalo":
            follow_up_record = ("Verificar representatividad de la muestra, ejecución del ensayo, tiempo desde mezclado, humedad de agregados, agua efectiva y dosificación de aditivos. "
                                "No corregir con agua sin procedimiento y autorización documentados. Conciliar la remisión y registrar la decisión del responsable de calidad.")
        elif classification == "Sin criterio comparable":
            follow_up_record = ("Completar el criterio aplicable con los documentos del proyecto y dejar trazabilidad "
                                "de la fuente antes de cerrar la evaluación.")
        else:
            follow_up_record = ""
        if fundida_field_finding(metadata):
            follow_up_record += " La observación de campo requiere revisión, independientemente del resultado numérico."
        if follow_up_record:
            rows.append(("Interpretación y seguimiento", "", follow_up_record))
        rows.extend(fundida_corrective_rows(metadata, classification))
        comparison_key = (*fundida_sector_key(row, metadata), metadata.get("mezcla"),
                          metadata.get("tipo_concreto"), measurement_method(metadata))
        value = measurement_value(reading, metadata)
        if metadata.get("mezcla") and comparison_key in previous:
            previous_hour, last_value = previous[comparison_key]
            change = value-last_value
            movement = "se mantuvo sin variación" if not change else f"{'aumentó' if change>0 else 'disminuyó'} {abs(change):.2f} {unit}"
            rows.append(("Comportamiento respecto del control precedente", "", f"La lectura {movement} frente al registro de las {previous_hour} del mismo sector, diseño y método. Se trata de una comparación descriptiva entre registros, no de una pérdida de consistencia medida en una misma muestra."))
        previous[comparison_key] = (hour, value)
        conditions = " ".join(filter(None, (
            technical_appearance(metadata), *field_control_phrases(metadata),
            CONCEPT_OBSERVATIONS.get(metadata.get("concepto_observacion"), ""),
            f"Forma consignada: {metadata['forma']}." if metadata.get("forma") else "",
        )))
        if conditions:
            rows.append(("Condiciones observadas", "", conditions))
        for message in sample_alerts(metadata):
            rows.append(("Alerta de resistencia", "", message))
        sample = " · ".join(filter(None, (metadata.get("codigo_muestra"), f"{metadata['cantidad_muestras']} muestras" if metadata.get("cantidad_muestras") else "", metadata.get("especimenes"))))
        if sample:
            rows.append(("Muestra moldeada", "", sample))
        notes_and_actions = "\n".join(filter(None, (notes, metadata.get("concepto_nota"), metadata.get("dictamen"))))
        recorded_action = " ".join(filter(None, (CONCEPT_ACTIONS.get(metadata.get("concepto_accion")),
                                                   metadata.get("acciones"))))
        if classification == "Fuera del intervalo" and recorded_action:
            rows.append(("Seguimiento consignado", "", recorded_action))
        if notes_and_actions:
            rows.append(("Observaciones de campo", "", notes_and_actions))
        concept_label, concept_text = fundida_integrated_assessment(reading,metadata)
        rows.append((concept_label, "", concept_text))
        if norm_summary(metadata):
            rows.append(("Referencias consignadas", "", norm_summary(metadata)))
        rows.append(("Responsable del registro", "", record_designation(metadata, username)))
        cards[title] = [
            (label, image, origin + evidence_path(identifier, key, source))
            for key, label, source in sample_photos(photo, metadata)
            if source and (image := pdf_jpeg(source))
        ]
        sections.append((title, rows))
    follow_up = fundida_follow_up(entries, ratings)
    for state, label in (("No cumple referencia máxima", "Desviaciones térmicas"),
                         ("Alerta preventiva", "Control térmico preventivo"),
                         ("Sin lectura válida", "Temperatura pendiente")):
        affected = [f"{row[2] or 'Registro '+str(row[0])} ({row[1]} · {item[1]})"
                    for (row, _), item in zip(entries,thermal) if item and item[0]==state]
        if affected:
            guidance = ("Verificar punto de ensayo, especificación aprobada y decisión técnica antes de la aceptación." if state == "No cumple referencia máxima" else
                        "Revisar exposición, tiempos, condiciones de colocación y protección/curado." if state == "Alerta preventiva" else
                        "Conciliar la evidencia con la lectura original; no emitir conformidad sin dato válido.")
            follow_up.append((label,"","; ".join(affected)+". "+guidance))
    if traceability_missing:
        identifiers = [f"{row[0]:05d}" for row, meta in entries if not row[2] or not meta.get("mezcla") or not
                       any(meta.get(key) for key in SAMPLE_LOCATION_FIELDS)]
        follow_up.append(("Trazabilidad pendiente", "", f"Registros {', '.join(identifiers)}. "
                          "Conciliar remisión, diseño o localización pendiente con la documentación de producción y colocación."))

    if not follow_up:
        follow_up.append(("Revisión de la jornada", "", "Las mediciones comparables se ubicaron dentro de los intervalos consignados. El registro de campo no contiene incidencias clasificadas para seguimiento."))
    compared = inside+outside
    conclusion = (f"De {compared} mediciones con criterio definido, {inside} se ubicaron dentro de tolerancia "
                  f"({100*inside/compared:.1f} %) y {outside} quedaron fuera del intervalo." if compared else
                  "Ninguna medición cuenta con un intervalo válido para emitir un concepto de conformidad.")
    if missing:
        conclusion += f" El cálculo excluye los registros sin criterio comparable ({missing})."
    if outside:
        conclusion += " El porcentaje global no compensa desviaciones individuales. Cada remisión afectada requiere una decisión documentada."
    if field_count:
        conclusion += " Las incidencias de campo requieren evaluación independiente del resultado de consistencia."
    sections.extend([
        ("05 · Conclusión técnica de la jornada", [
            ("Consistencia del concreto fresco", "", conclusion),
            *([("Temperatura del concreto", "", f"Sobre el máximo de referencia: {thermal_fail}; en vigilancia preventiva: {thermal_alert}; dentro de referencia sin alerta: {thermal_counts['Cumple referencia máxima']}. "
                f"La cobertura térmica fue {len(thermal_valid)}/{len(entries)}; no extrapolar a registros sin ensayo.")] if any(thermal) else []),
            ("Alcance de la decisión", "", "La evaluación sustenta únicamente los resultados de concreto fresco. La aceptación definitiva corresponde al responsable facultado, con la especificación aprobada, trazabilidad y resultados de resistencia."),
        ]),
        ("06 · Seguimiento y cierre", follow_up),
    ])
    photo = admin_report_signature(issued_by)
    signature = pdf_jpeg(photo) if photo else None
    return checklist_pdf(f"Fecha: {day} · Informe GO-{day.replace('-', '')}", None,
                         sections, cards=cards, signature_image=signature, card_statuses=card_statuses, diagrams=diagrams,
                         overview=(("Mediciones", len(entries)), ("Dentro del intervalo", inside),
                                   ("Fuera del intervalo", outside), ("Sin criterio", missing)))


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


def concrete_page(token, day="", values=None, error="", username="", identifier=None):
    values = values or {}
    def attr(name, default=""):
        return escape(values.get(name, [default])[0], quote=True)
    feedback = f'<p class="wide error" role="alert">{escape(error)}</p>' if error else ""
    action_url = f"/concreto/editar/{identifier}" if identifier is not None else "/concreto/asentamientos"
    heading = "Editar asentamiento" if identifier is not None else "Registrar Asentamiento Nuevo"
    revision_input = f'<input type="hidden" name="revision" value="{attr("revision")}">' if identifier is not None else ""
    fluidity = select_options("fluidez_observada", ((v, v) for v in FLUIDITY_OPTIONS), values.get("fluidez_observada", [""])[0])
    aspect = select_options("aspecto_observado", ((v, v) for v in ASPECT_OPTIONS), values.get("aspecto_observado", [""])[0])

    stamp = local_timestamp()
    if identifier is not None:
        with connect(SAMPLES_DB) as db:
            stored = db.execute("SELECT sample_date, sample_time FROM samples WHERE id=?", (identifier,)).fetchone()
        if stored:
            stamp = " ".join(stored)
    if username == ADMIN_USERNAME and values.get("fecha") and values.get("hora"):
        try:
            stamp = " ".join(admin_sample_timestamp(values["fecha"][0], values["hora"][0]))
        except ValueError:
            pass
    def choices(name, target, legend):
        selected = values.get(name, ["no"])[0]
        options = "".join(
            f'<label><input type="radio" name="{name}" value="{value}" aria-controls="{target}"'
            f'{" checked" if value == selected else ""}><span>{text}</span></label>'
            for value, text in (("si", "Sí"), ("no", "No"))
        )
        return f'<fieldset class="wide concrete-choice" data-target="{target}"><legend>{legend}</legend>{options}</fieldset>'

    def common_select(key, label, labels, blank="Seleccionar"):
        selected = values.get(key, [""])[0]
        if key in ("eje_alfabetico","eje_numerico"):
            # Generate the large dropdowns only when the user actually opens them.
            initial=((selected,selected),) if selected else ()
            control=select_options(key,initial,selected,blank).replace("<select ",f'<select data-lazy-options="{key}" ',1)
            return f'<label>{label}{control}</label>'
        return f'<label>{label}{select_options(key, ((v, v) for v in labels), selected, blank)}</label>'

    names = mix_names()
    old_mix = values.get("mezcla", [""])[0]
    if identifier is not None and old_mix and old_mix not in names:
        names.append(old_mix)
    test_choices=[]
    test_panels=[]
    for key,label in OTHER_TEST_FIELDS:
        photo_key=TEST_PHOTOS.get(key)
        checked=key in values.get("ensayo_activo",[]) or attr(key) or (photo_key and attr(photo_key))
        title="Aire · método de presión" if key=="contenido_aire" else label.split(" (")[0]
        test_choices.append(f'<label style="display:flex;align-items:center;gap:.6rem"><input type="checkbox" style="width:1.25rem;min-height:1.25rem" name="ensayo_activo" value="{key}" {"checked" if checked else ""}>{title}</label>')
        if key=="otros_resultados":
            control=f'<textarea name="{key}" maxlength="2000" rows="3" placeholder="Nombre, resultado y unidad">{attr(key)}</textarea>'
        else:
            control=f'<input name="{key}" inputmode="decimal" maxlength="12" value="{attr(key)}">'
        picture=photo_control(photo_key,"Foto de "+title.lower(),values.get(photo_key,[""])[0],identifier) if photo_key else ""
        test_panels.append(f'<div class="wide" data-test-panel="{key}"><label>{label}{control}</label>{picture}</div>')
    type_key = values.get("tipo_concreto", ["convencional" if identifier is None else ""])[0]
    method = CONCRETE_TYPES[type_key][1] if type_key in CONCRETE_TYPES else values.get("metodo_medicion", ["slump"])[0]
    metric, unit, default_tolerance, presets = MEASUREMENT_SETTINGS[method]
    type_options = select_options("tipo_concreto", ((key, label) for key, (label, _) in CONCRETE_TYPES.items()), type_key, "Seleccionar tipo")
    specified = values.get("objetivo", [""])[0]
    measured = values.get("asentamiento", [""])[0]
    def options_for(value, options, suffix):
        return select_options(
            value, ((option, measured_value_text(option, suffix) if value == "asentamiento" else measurement_option(option, suffix)) for option in options),
            measured if value == "asentamiento" else specified,
        )
    target_select = options_for("objetivo", measurement_choices(presets, specified), unit)
    measured_select = options_for("asentamiento", measurement_choices(presets, measured), unit).replace("<select ", "<select required ", 1)
    measurement_config = json.dumps({
        "measuredLabels": {
            key: {value: measured_value_text(value, suffix) for value in options}
            for key, (_, suffix, _, options) in MEASUREMENT_SETTINGS.items()
        },
        "types": {key: data[1] for key, data in CONCRETE_TYPES.items()},
        "settings": {
            key: (label, suffix, tolerance, [(value, measurement_option(value, suffix)) for value in options])
            for key, (label, suffix, tolerance, options) in MEASUREMENT_SETTINGS.items()
        },
        "initialMethod": method,
        "initialTarget": [specified, measurement_option(specified, unit)] if specified in measurement_choices(presets, specified) else None,
        "initialMeasured": [measured, measurement_option(measured, unit)] if measured in measurement_choices(presets, measured) else None,
        "historicalTolerance": values.get("tolerancia", [""])[0] if not type_key else "",
    })
    shown_tolerance = default_tolerance if type_key else values.get("tolerancia", [""])[0]
    chosen_type = values.get("tipo_elemento", [""])[0]
    chosen_name = (
        CONCRETE_ELEMENTS[chosen_type][0] if chosen_type in CONCRETE_ELEMENTS and chosen_type != "otro"
        else values.get("elemento", [""])[0].strip()
    )
    identification = element_identification(chosen_name, {
        key: values.get(key, [""])[0] for key in (*SAMPLE_LOCATION_FIELDS,"tipo_elemento","pantalla_codigo","nivel_muestra")
    }) if chosen_name else ""
    return f"""
<a class="back" href="/concreto/registros?fecha={day or concrete_today()}">Volver al historial</a>
<section class="module"><h2>{heading}</h2>
<form method="post" action="{action_url}" data-site="{escape(WORK_SITE)}" data-timestamp-editable="{1 if username == ADMIN_USERNAME else 0}" class="sample-form">
{revision_input}
<input type="hidden" name="sesion" value="{escape(token, quote=True)}">
{feedback}
{(f'<label>Fecha del registro<input type="date" name="fecha" value="{escape(stamp[:10], quote=True)}" required></label><label>Hora del registro<input type="time" name="hora" step="1" value="{escape(stamp[11:19], quote=True)}" required></label><p class="wide sample-tip">Fecha y hora editables por el administrador. Las fotos nuevas y los informes usarán estos valores.</p>') if username == ADMIN_USERNAME else (f'<input type="hidden" name="fecha" value="{escape(stamp[:10])}"><input type="hidden" name="hora" value="{escape(stamp[11:])}"><strong class="wide" id="sample-clock">Fecha: {display_co(stamp[:10])} &nbsp; Hora: {display_co(stamp[11:])}</strong><p class="wide sample-tip">Fecha y hora asignadas automáticamente por el sistema.</p>')}
<script>
(() => {{
 const recordForm=document.currentScript.closest('form');
 recordForm.dataset.serverEpoch=String(Date.parse('{local_timestamp().replace(" ","T")}-05:00'));
 recordForm.dataset.serverPerf=String(performance.now());
 if ({json.dumps(identifier is not None or username == ADMIN_USERNAME)}) return;
 const fields=document.currentScript.form?.elements || document.currentScript.closest('form').elements;
 const start=performance.now(), base=Date.parse('{stamp.replace(" ","T")}Z');
 function tick(){{
   const local=new Date(base+performance.now()-start).toISOString();
   fields.fecha.value=local.slice(0,10);
   fields.hora.value=local.slice(11,19);
   document.getElementById('sample-clock').textContent='Fecha: '+displayCO(fields.fecha.value)+'  Hora: '+displayCO(fields.hora.value);
 }}
 tick();
 setInterval(tick,1000);
}})();
</script>
<label>Número de remisión interna<input readonly value="{attr('remisión', 'Sin remisión') if identifier is not None else 'REM con muestra / RAS sin muestra; consecutivo anual de cuatro dígitos al guardar'}"></label>
{concrete_element_picker(values)}
<fieldset class="wide column-picker" id="beam-picker" hidden><legend>Ejes de la viga</legend>
<input type="hidden" name="ejes_viga" value="{attr('ejes_viga')}">
<div><select aria-label="Letra del eje de viga" id="beam-letter">{''.join(f'<option>{x}</option>' for x in COLUMN_LETTERS)}</select>
<select aria-label="Número del eje de viga" id="beam-number">{''.join(f'<option>{x}</option>' for x in range(1,100))}</select>
<button type="button" id="beam-add">+ Agregar eje</button></div>
<div id="beam-list" aria-live="polite"></div></fieldset>
{common_select("eje_alfabetico", "Eje alfabético", AXES_ALPHA)}
{common_select("eje_numerico", "Eje numérico", AXES_NUMBER)}
<fieldset class="wide column-picker"><legend>Columnas</legend>
<input type="hidden" name="columna" value="{', '.join(column_codes(values.get('columna',[''])[0]))}">
<div><select id="column-code" data-lazy-options="columnas" aria-label="Seleccionar columna"><option value="">Seleccionar columna</option></select>
<button type="button" id="add-column">+ Agregar columna</button></div>
<div id="selected-columns" aria-live="polite"></div></fieldset>
<label class="wide" id="otro-elemento">Nombre del elemento si elegiste Otro
<input name="elemento" maxlength="120" value="{attr('elemento')}" placeholder="Ej. ménsula"></label>
<label id="wall-code" hidden>Código de pantalla
<input name="pantalla_codigo" list="wall-options" value="{attr('pantalla_codigo')}" placeholder="W04" maxlength="7">
<datalist id="wall-options">{''.join(f'<option value="W{i:02}"></option>' for i in range(1,100))}</datalist></label>
<label>Nivel de fundida (m)
<input name="nivel_muestra" list="level-options" value="{attr('nivel_muestra')}" placeholder="Ej. +0,50 o -1,25" maxlength="14">
<datalist id="level-options">{''.join(f'<option value="{i/2:+.2f}"></option>' for i in range(-10,21))}</datalist></label>
<label class="wide">Nombre automático de la muestra
<textarea id="identificacion-elemento" readonly rows="2" placeholder="Selecciona el elemento y los ejes">{escape(identification)}</textarea></label>
<label>Tipo de concreto{type_options}</label>
<fieldset class="wide sample-form sample-group" id="diametros" hidden disabled>
<legend>Extensión promedio</legend>
<label>Diámetro 1 (cm)<input name="diametro_1" inputmode="decimal" maxlength="6" value="{attr('diametro_1')}" placeholder="Ej. 60"></label>
<label>Diámetro 2 (cm)<input name="diametro_2" inputmode="decimal" maxlength="6" value="{attr('diametro_2')}" placeholder="Ej. 63"></label>
<output class="wide" id="promedio-extension" aria-live="polite"></output>
</fieldset>
<label><span id="medicion-etiqueta">{metric} · valor medido ({unit})</span>{measured_select}<span id="range-warning" class="range-alert" role="alert" hidden></span></label>
{common_select("mezcla", "Diseño de mezcla", names, "Seleccionar diseño")}
<label><span id="objetivo-etiqueta">{metric} · valor especificado ({unit})</span>{target_select}</label>
<label>Tolerancia del método
<input id="tolerancia-visible" value="{escape(('±' + shown_tolerance + ' ' + unit) if shown_tolerance else 'Sin consignar', quote=True)}" readonly>
<input type="hidden" name="tolerancia" value="{escape(shown_tolerance, quote=True)}"></label>
<label>Responsable del registro<input value="{escape(assignment(username), quote=True)}" readonly></label>
<label>Resultado de inspección visual (){select_options("asc19_visual", (("conforme","Conforme"),("no_conforme","No conforme")), values.get("asc19_visual",[""])[0], "No evaluado")}</label>
{('<label class="wide"><input type="checkbox" name="asc19_review" value="si"> Confirmo que he revisado este registro ()</label>') if can_build_concrete_report(username) else ""}

<div class="wide sample-group"><strong>Ubicación automática de las fotos</strong>
<p id="geo-status" role="status">La fotografía se prepara sin esperar al GPS. Si llega una ubicación precisa, se actualiza el sello mientras el formulario sigue abierto. Si guardas antes, se conserva la información de ubicación disponible.</p>
<button type="button" id="geo-retry">Actualizar ubicación</button>
<p>Google Maps abre el punto al tocar el enlace. Las tomas simultáneas comparten la consulta GPS en curso, sin reutilizar una dirección de una consulta anterior. Puedes actualizar la ubicación si te desplazas. Se consulta la dirección disponible en Photon con el GPS del dispositivo. La dirección automática requiere precisión GPS de 5 m o mejor y una vía a 5 m o menos. Si supera 5 m, se busca solo la ciudad y el departamento aproximados. Si faltan, pulsa Actualizar ubicación. La numeración depende del mapa. En galería se usa el lugar de carga. <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noopener noreferrer">© OpenStreetMap</a></p>
<details><summary>Revisar barrio y comuna</summary>
<label>Barrio<input id="photo-district" maxlength="65" placeholder="Ej. Ciudadela Simón Bolívar"></label>
<label>Número de comuna<input id="photo-comuna" inputmode="numeric" pattern="[0-9]+" maxlength="3" placeholder="Ej. 8"></label>
</details></div>
{photo_control("foto", "Foto de Expansión" if method == "expansion" else "Foto de Asentamiento", values.get("foto", [""])[0], identifier)}
{diameter_editor(1,values)}
<div class="wide" id="foto-segunda" hidden>
{photo_control("foto_extension", "Foto de extensión · Diámetro 2", values.get("foto_extension", [""])[0], identifier)}
</div>
{diameter_editor(2,values)}
<div class="wide" id="mark-editor" hidden>
<input type="hidden" name="marca_foto" value="{attr('marca_foto')}">
<label>Graduación de referencia del flexómetro
{select_options("escala_mm", TAPE_MARKS.items(), values.get("escala_mm", ["100"])[0], "Usar medida manual")}</label>
<input type="hidden" name="marca_escala" value="{attr('marca_escala')}">
<p id="photo-advice">Toma la foto de frente, con el flexómetro vertical. El cero, la graduación elegida y el borde inferior de la varilla deben verse con claridad.</p>
<p role="status" id="mark-help"></p>
{marked_photo("")}
<output id="estimate" aria-live="polite"></output>
<label class="verify-reading" hidden><input type="checkbox" name="lectura_verificada" value="si" {"checked" if values.get("lectura_verificada") == ["si"] else ""}>Confirmo que coincide con la lectura de campo.</label>
<div><button type="button" id="reset-mark">Volver a marcar</button></div>
</div>
{choices("hacer_muestra", "campos-muestra", "¿Se va a hacer una muestra de concreto?")}
<div class="wide sample-form" id="campos-muestra">
{sample_inputs(values)}</div>
{choices("hacer_otros_ensayos", "campos-otros-ensayos", "¿Se van a hacer otros ensayos?")}
<div class="wide sample-form sample-group" id="campos-otros-ensayos">
<input type="hidden" name="ensayos_guiados" value="1">
{''.join(test_choices)}
{''.join(test_panels)}
</div>
<fieldset class="wide sample-group"><legend>Normas seleccionadas automáticamente</legend>
<div id="norm-list" aria-live="polite"></div></fieldset>
<label>Fluidez observada{fluidity}</label>
<label>Aspecto observado{aspect}</label>
{concept_builder(values)}
{correction_fields(values)}
<label class="wide">Novedad durante la prueba
{select_options("novedad_campo", FIELD_NOTES.items(), values.get("novedad_campo", [""])[0], "Seleccionar si aplica")}</label>
<div class="wide" id="save-status" role="alert" hidden style="position:sticky;bottom:0;z-index:8;padding:.8rem;background:#fff1df;color:#962f00;font-weight:bold"></div>
<div class="wide"><button id="guardar" type="submit">Guardar registro</button></div>
</form>
</section>
<img hidden id="concrete-photo-logo" src="{BRAND_URL}" alt="Loconstruimos.co">
{PHOTO_JS}
<script>
(() => {{
  {SAVE_SCRIPT}
  {SAMPLE_SCRIPT}
  for (const choice of document.querySelectorAll('.concrete-choice')) {{
    const fields = document.getElementById(choice.dataset.target);
    const controls = fields.querySelectorAll('input, select, textarea');
    function update() {{
      const enabled = choice.querySelector('input:checked')?.value === 'si';
      fields.hidden = !enabled;
      for (const control of controls) control.disabled = !enabled;
      if(fields===sampleBox) {{
        if(enabled) document.getElementById('sample-design').append(design);
        else home.after(design);
      }}
    }}
    choice.addEventListener('change', update);
    update();
  }}
  // Populate only the dropdown the operator uses. Saved values stay selected.
  for(const select of document.querySelectorAll('[data-lazy-options]')) {{
    function populate() {{
      if(select.dataset.loaded)return;
      select.dataset.loaded='1';
      const selected=select.value;
      const letters='ABCDEFGHIJKLMNOPQRSTUVWXYZ'.split('');
      const nums=Array.from({{length:99}},(_,i)=>String(i+1));
      const fragment=document.createDocumentFragment();
      fragment.append(new Option(select.options[0].textContent,''));
      if(select.dataset.lazyOptions==='columnas') {{
        for(const n of nums) {{
          const group=document.createElement('optgroup');group.label='Eje '+n;
          for(const l of letters)group.append(new Option(n+l,n+l));
          fragment.append(group);
        }}
      }} else {{
        const numeric=select.dataset.lazyOptions==='eje_numerico';
        const list=numeric?nums:letters;
        const add=v=>fragment.append(new Option('Eje '+v,'Eje '+v));
        for(const a of list)add(a);
        for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++)add(list[i]+'-'+list[j]);
        if(numeric)add('99-99');
      }}
      select.replaceChildren(fragment);
      if(selected && !Array.from(select.options).some(option=>option.value===selected))select.add(new Option(selected,selected));
      select.value=selected;
    }}
    select.addEventListener('pointerdown',populate,{{once:true}});
    select.addEventListener('focus',populate,{{once:true}});
    select.addEventListener('keydown',populate,{{once:true}});
  }}
  const identification = document.getElementById('identificacion-elemento');
  const concreteForm = identification.closest('form');
  const other = document.getElementById('otro-elemento');
  const otherInput = concreteForm.elements.elemento;
  const columnSelect = document.getElementById('column-code');
  const columnList = document.getElementById('selected-columns');
  const columnField = concreteForm.elements.columna;
  const codes = new Set(columnField.value.split(',').map(code => code.trim()).filter(Boolean));
  const addColumn = document.getElementById('add-column');
  function renderColumns() {{
    columnList.replaceChildren();
    for (const code of [...codes].sort((a,b)=>a.localeCompare(b, "es", {{numeric:true}}))) {{
      const chip = document.createElement('button');
      chip.type = 'button';
      chip.textContent = code + ' ×';
      chip.setAttribute('aria-label', 'Quitar columna ' + code);
      chip.onclick = () => {{
        codes.delete(code);
        renderColumns();
      }};
      columnList.append(chip);
    }}
    updateIdentification();
  }}
  addColumn.onclick = () => {{
    if (!columnSelect.value) return;
    codes.add(columnSelect.value);
    columnSelect.value = '';
    renderColumns();
    columnSelect.focus();
  }};
  const beamBox=document.getElementById('beam-picker');
  const beamField=concreteForm.elements.ejes_viga;
  const letter=document.getElementById('beam-letter'), number=document.getElementById('beam-number');
  const beamAdd=document.getElementById('beam-add'), beamList=document.getElementById('beam-list');
  const beam=new Set(beamField.value.split(',').map(v=>v.trim()).filter(Boolean));
  function drawBeam() {{
    beamField.value=[...beam].join(', ');
    beamList.replaceChildren();
    for(const code of beam) {{
      const btn=document.createElement('button');
      btn.type='button';btn.textContent=code+' ×';btn.setAttribute('aria-label','Quitar eje '+code);
      btn.onclick=()=>{{ beam.delete(code);drawBeam();updateIdentification(); }};
      beamList.append(btn);
    }}
  }}
  function advanceBeam() {{
    while(beam.has(letter.value+number.value)&&Number(number.value)<99) number.value=String(Number(number.value)+1);
  }}
  beamAdd.onclick=()=>{{
    beam.add(letter.value+number.value);advanceBeam();drawBeam();updateIdentification();
  }};
  drawBeam();advanceBeam();
  function updateIdentification() {{
    const pending = columnSelect.value;
    addColumn.disabled = !pending || codes.has(pending);
    const selectedCodes = new Set(codes);
    if (pending) selectedCodes.add(pending);
    columnField.value = [...selectedCodes].sort((a,b) => a.localeCompare(b, 'es', {{numeric:true}})).join(', ');
    const selected = concreteForm.querySelector('[name="tipo_elemento"]:checked');
    const manual = selected?.value === 'otro' || (!selected && otherInput.value.trim() !== '');
    other.hidden = !manual;
    otherInput.disabled = !manual;
    otherInput.required = selected?.value === 'otro';
    const name = manual ? otherInput.value.trim() : selected?.dataset.elementLabel;
    const kind=selected?.value;
    const isBeam=kind==='viga';
    beamBox.hidden=beamBox.disabled=!isBeam;
    beamAdd.disabled=beam.has(letter.value+number.value);
    const legacy={str(bool(identifier and chosen_type=="viga" and not attr("ejes_viga"))).lower()} && !beam.size;
    for(const key of ['eje_alfabetico','eje_numerico']) {{
      const control=concreteForm.elements[key];
      control.disabled=control.closest('label').hidden=isBeam&&!legacy;
    }}
    const oldPicker=columnField.closest('fieldset');
    oldPicker.disabled=oldPicker.hidden=isBeam&&!legacy;
    const wall=concreteForm.elements.pantalla_codigo;
    wall.disabled=document.getElementById('wall-code').hidden=!['pantalla','columna_pantalla'].includes(kind);
    const axes=['eje_alfabetico','eje_numerico'].map(key=>concreteForm.elements[key].value.replace(/^Eje /,'')).filter(Boolean);
    if(columnField.value) axes.push(columnField.value.split(', ').join('-'));
    if(isBeam&&!legacy) {{
      axes.length=0;
      if(beam.size)axes.push([...beam].join('-'));
    }}
    const parts=[['columna','columna_pantalla'].includes(kind)?(selectedCodes.size>1?'Columnas':'Columna'):name];
    if(axes.length)parts.push((axes.length===1 && !axes[0].includes("-")?"Eje ":"Ejes ")+axes.join(' / '));
    if(kind==='columna_pantalla')parts.push('Pantalla');
    if(!wall.disabled && wall.value.trim())parts.push(wall.value.trim().toUpperCase());
    const raw=concreteForm.elements.nivel_muestra.value.trim().toUpperCase().replace(/^N/,'').trim().replace(',','.');
    const level=Number(raw);
    if(raw && Number.isFinite(level))parts.push('N'+(level>=0?'+':'')+level.toFixed(Number(level.toFixed(2))===level?2:3));
    identification.value=name?parts.join(' '):'';
    queueMicrotask(()=>concreteForm.dispatchEvent(new Event('identificationchange')));
  }}
  concreteForm.addEventListener('input', updateIdentification);
  concreteForm.addEventListener('change', updateIdentification);
  renderColumns();
  const config = {measurement_config.replace("<", "\u003c")};
  const type = concreteForm.elements.tipo_concreto;
  let activeMethod = config.initialMethod;
  const diameters = document.getElementById('diametros');
  const diameterInputs = Array.from(diameters.querySelectorAll('input'));
  const average = document.getElementById('promedio-extension');
  const secondPhoto = document.getElementById('foto-segunda');
  const readingSelect = concreteForm.elements.asentamiento;
  function updateAverage() {{
    const expansion = activeMethod === 'expansion';
    diameters.hidden = diameters.disabled = secondPhoto.hidden = !expansion;
    secondPhoto.querySelector('fieldset').disabled = !expansion;
    const values = diameterInputs.map(input => input.value.trim().replace(',', '.'));
    const calculating = expansion && values.some(Boolean);
    const previous = readingSelect.querySelector('[data-average]');
    if (previous) {{
      previous.remove();
      readingSelect.value = '';
    }}
    readingSelect.disabled = calculating;
    readingSelect.hidden = calculating;
    document.getElementById('medicion-etiqueta').hidden = calculating;
    average.textContent = '(Diámetro 1 + Diámetro 2) ÷ 2';
    const valid = values.map(v => /^[0-9]{{1,3}}(?:[.][0-9]{{1,2}})?$/.test(v) && Number(v) > 0);
    diameterInputs.forEach((input, index) => {{
      input.setCustomValidity(calculating && !valid[index] ? 'Ingresa un diámetro positivo con hasta dos decimales.' : '');
    }});
    if (!calculating) return;
    readingSelect.value = '';
    if (!valid.every(Boolean)) {{
      average.textContent = 'Completa los dos diámetros en centímetros.';
      return;
    }}
    const [a,b] = values.map(v => Math.round(Number(v) * 100));
    const mean = String((a+b)/200);
    const option = new Option(mean + ' cm', mean, true, true);
    option.dataset.average = 'true';
    readingSelect.add(option);
    option.selected = true;
    average.textContent = '(' + values.join(' + ') + ') ÷ 2 = ' + mean + ' cm';
  }}
  for (const input of diameterInputs) {{
    input.addEventListener('input', updateAverage);
    input.addEventListener('change', updateAverage);
  }}
  const methodNorms={json.dumps(METHOD_NORMS)}, testNorms={json.dumps(TEST_NORMS)}, normText={json.dumps(NORMS)};
  const checks=Array.from(concreteForm.querySelectorAll('[name="ensayo_activo"]'));
  function syncNorms() {{
    const codes=[methodNorms[config.types[type.value] || config.initialMethod]];
    if(concreteForm.elements.hacer_muestra.value==='si') codes.push('{SPECIMEN_NORM}');
    const extra=concreteForm.elements.hacer_otros_ensayos.value==='si';
    for(const box of checks) {{
      const active=extra && box.checked;
      const panel=concreteForm.querySelector('[data-test-panel="'+box.value+'"]');
      panel.hidden=!active;
      for(const input of panel.querySelectorAll('input,textarea,button'))input.disabled=!active;
      if(active && testNorms[box.value])codes.push(testNorms[box.value]);
    }}
    document.getElementById('norm-list').replaceChildren(...codes.map(code=>{{
      const line=document.createElement('p');
      line.className='sample-tip';
      line.textContent=code+' · '+normText[code];
      return line;
    }}));
  }}
  concreteForm.addEventListener('change',e=>{{
    if(['tipo_concreto','hacer_muestra','hacer_otros_ensayos','ensayo_activo'].includes(e.target.name))syncNorms();
  }});
  syncNorms();
  function updateMeasurement() {{
    const method = config.types[type.value] || config.initialMethod;
    const [label, unit, tolerance, targets] = config.settings[method];
    const sameMethod = method === activeMethod;
    for (const [control, initial] of [
      [concreteForm.elements.objetivo, config.initialTarget],
      [concreteForm.elements.asentamiento, config.initialMeasured]
    ]) {{
      const previous = sameMethod ? control.value : '';
      const allowed = [...targets];
      if (method === config.initialMethod && initial && !allowed.some(([value]) => value === initial[0])) {{
        allowed.push(initial);
        allowed.sort((a, b) => Number(a[0]) - Number(b[0]));
      }}
      const measuredLabels = config.measuredLabels[method];
      control.replaceChildren(new Option('Seleccionar', ''), ...allowed.map(([value, text]) =>
        new Option(control.name === 'asentamiento' ? measuredLabels[value] ?? text : text, value)));
      if (allowed.some(([value]) => value === previous)) control.value = previous;
    }}
    activeMethod = method;
    if (!sameMethod) resetMark();
    const shownTolerance = type.value ? tolerance : config.historicalTolerance;
    concreteForm.elements.tolerancia.value = shownTolerance;
    document.getElementById('tolerancia-visible').value = shownTolerance ? '±' + shownTolerance + ' ' + unit : 'Sin consignar';
    document.getElementById('foto-titulo-foto').textContent = method === 'expansion' ? 'Foto de extensión · Diámetro 1' : 'Foto de ' + label;
    updateAverage();
    document.getElementById('medicion-etiqueta').textContent = label + ' · valor medido (' + unit + ')';
    document.getElementById('objetivo-etiqueta').textContent = label + ' · valor especificado (' + unit + ')';
  }}
  type.addEventListener('change', updateMeasurement);
  updateMeasurement();
  const builder = document.querySelector('.concept-builder');
  if (!builder) return;
  const form = builder.closest('form');
  const preview = document.getElementById('concepto-borrador');
  const observationPhrases = {json.dumps(CONCEPT_OBSERVATIONS, ensure_ascii=False)};
  const actionPhrases = {json.dumps(CONCEPT_ACTIONS, ensure_ascii=False)};
  const controls = {json.dumps({key: {code: value[1] for code, value in choices.items()} for key, (_, choices) in FIELD_CONTROL.items()}, ensure_ascii=False)};
  {MARK_SCRIPT}
  {DIAMETER_SCRIPT}
  const corrections = form.querySelector('.correction-fields');
  const nextStep = document.getElementById('follow-up');
  concreteForm.addEventListener('stampchange',()=>updateConcept(),true);
  function updateConcept() {{
    const measured = form.elements.asentamiento.value.trim();
    const values = [measured, form.elements.objetivo.value, form.elements.tolerancia.value];
    const comparable = values.every(value => value.trim() !== '' && Number.isFinite(Number(value)) && Number(value) >= 0);
    const [reading, target, tolerance] = values.map(value => Math.round(Number(value) * 10000));
    const outside = comparable && Math.abs(reading - target) > tolerance;
    const state = !comparable ? 'pending' : outside ? 'alert' : 'ok';
    form.elements.asentamiento.dataset.result = state;
    average.dataset.result = state;
    const warning = document.getElementById('range-warning');
    warning.hidden = !outside;
    if (outside) {{
      const low = Math.max(0, target - tolerance) / 10000;
      const high = (target + tolerance) / 10000;
      warning.textContent = 'Alerta · Medición fuera de tolerancia. Rango de ' + low + ' a ' + high + ' ' + config.settings[activeMethod][1] + '.';
    }}
    showMark(state);
    diameterViews.forEach(draw=>draw(state));
    corrections.hidden = corrections.disabled = !outside;
    nextStep.hidden = form.elements.concepto_accion.disabled = !outside;
    const observation = form.elements.concepto_observacion.selectedOptions[0];
    const action = form.elements.concepto_accion.selectedOptions[0];
    preview.textContent = [
      measured ? config.settings[activeMethod][0] + ': ' + form.elements.asentamiento.selectedOptions[0].textContent + '.' : '',
      ...Object.entries(controls).map(([key, phrases]) => phrases[form.elements[key].value] || ''),
      observationPhrases[observation?.value] || '',
      outside ? actionPhrases[action?.value] || '' : '',
      !comparable ? 'Para evaluar la consistencia se necesitan la medición, el valor especificado y la tolerancia.'
        : outside ? 'El resultado está fuera del intervalo de tolerancia.' : {json.dumps(ACCEPTANCE_TEXT, ensure_ascii=False)}
    ].filter(Boolean).join(' ');
  }}
  form.addEventListener('input', updateConcept);
  form.addEventListener('change', updateConcept);
  updateConcept();
}})();
</script>
"""


def users_page(accounts, token, saved=False, error="", updated=False):
    feedback = (
        f'<p class="error" role="alert">{escape(error)}</p>' if error else
        '<p role="status">Usuario creado correctamente.</p>' if saved else '<p role="status">Cambios guardados.</p>' if updated else ""
    )
    signed_users = accounts.signed_usernames()
    with connect(accounts.database) as db:
        inactive = {x[0] for x in db.execute("SELECT username FROM users WHERE password_hash=?",(bytes(32),))}
    machines = {u: accounts.assigned_machine(u) for u in accounts.usernames()}
    rows = "".join(
        f'<tr><td>{escape(username)}{" · Pendiente de contraseña" if username in inactive else ""}</td><td>{ROLES[role_of(username)]}</td><td>{escape(EQUIPMENT[machines[username]][0]) if machines[username] else "Consulta general SST" if role_of(username)=="sst" else "Equipo pendiente" if role_of(username)=="equipos" else "Encargado de obra" if role_of(username)=="obra" else escape(assignment(username))}</td><td>{"Registrada" if username in signed_users and role_of(username)=="concreto" else "—"}</td></tr>'
        for username in accounts.usernames()
    )
    names = accounts.usernames()
    access_options = "".join(f'<option value="{escape(u)}" data-area="{role_of(u)}" data-machine="{machines[u]}">{escape(u)} · {ROLES[role_of(u)]}</option>' for u in names if u != ADMIN_USERNAME)
    areas = '<label>Área de trabajo<select name="area" required><option value="concreto">Concreto</option><option value="obra">Actividades de Obra</option><option value="equipos">Herramienta y equipos</option><option value="sst">Coordinadora SST · Solo consulta</option></select></label>'
    areas += '<label data-equipo>Equipo u oficio asignado' + select_options("equipo", ((k,v[0]) for k,v in EQUIPMENT.items())) + '</label>'
    names = [u for u in names if role_of(u) in ("administrativo","concreto")]
    users = select_options("usuario_cargo", ((name, name) for name in names))
    jobs = select_options("cargo_registro", ((job, job) for job in DESIGNATIONS))
    designs = "".join(f"<li>{escape(name)}</li>" for name in mix_names()) or "<li>Sin diseños registrados.</li>"
    return f"""
<a class="back" href="/">Volver al inicio</a>
<section class="module"><h2>Accesos por área</h2>
{feedback}
<p>Para activar las cuentas concreto, equipos, obra y sst, asigna una contraseña a cada una. Para reasignar personal, selecciona la cuenta y cambia el área. Deja la contraseña vacía para conservarla.</p>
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
   const pad=form.querySelector('.lab-signature');
   if(pad){{
    pad.disabled=f.area.value!=='concreto';
    pad.style.display=pad.disabled?'none':'';
   }}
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
<fieldset class="wide lab-signature">
<legend>Firma del laboratorista (opcional)</legend>
<p id="lab-signature-help">Dibuja la firma con el dedo o el mouse en el recuadro.</p>
<canvas id="lab-signature-pad" width="600" height="220" aria-label="Recuadro para dibujar la firma" aria-describedby="lab-signature-help"></canvas>
<input type="hidden" name="firma_laboratorista">
<button type="button" id="lab-signature-clear">Borrar firma</button>
<span id="lab-signature-status" role="status"></span>
</fieldset>
<div class="wide"><button type="submit">Crear usuario</button></div>
</form></section>
<script>
(() => {{
  const canvas = document.getElementById('lab-signature-pad');
  const form = canvas.closest('form');
  const status = document.getElementById('lab-signature-status');
  const ctx = canvas.getContext('2d');
  if (!ctx) return;
  let pointer = null;
  let drawn = false;
  function clear() {{
    ctx.fillStyle = '#fff';
    ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.strokeStyle = '#18212b';
    ctx.lineWidth = 3;
    ctx.lineCap = 'round';
    ctx.lineJoin = 'round';
    drawn = false;
  }}
  function point(event) {{
    const box = canvas.getBoundingClientRect();
    return [(event.clientX - box.left) * canvas.width / box.width,
            (event.clientY - box.top) * canvas.height / box.height];
  }}
  canvas.addEventListener('pointerdown', event => {{
    if (pointer !== null || event.button !== 0) return;
    pointer = event.pointerId;
    canvas.setPointerCapture(pointer);
    ctx.beginPath();
    ctx.moveTo(...point(event));
  }});
  canvas.addEventListener('pointermove', event => {{
    if (event.pointerId !== pointer) return;
    ctx.lineTo(...point(event));
    ctx.stroke();
    drawn = true;
    status.textContent = '';
  }});
  for (const eventName of ['pointerup', 'pointercancel', 'lostpointercapture']) {{
    canvas.addEventListener(eventName, event => {{
      if (event.pointerId === pointer) pointer = null;
    }});
  }}
  document.getElementById('lab-signature-clear').addEventListener('click', () => {{
    clear();
    status.textContent = 'Firma borrada.';
  }});
  form.addEventListener('submit', () => {{
    form.elements.firma_laboratorista.value = drawn ? canvas.toDataURL('image/jpeg', 0.8) : '';
  }});
  clear();
}})();
</script>

<section class="module"><h2>Usuarios registrados</h2>
<div class="table-wrap"><table><thead><tr><th>Usuario</th><th>Perfil</th><th>Cargo o equipo asignado</th><th>Firma de laboratorio</th></tr></thead>
<tbody>{rows}</tbody></table></div></section>
<section class="module"><h2>Cargo en Concreto</h2>
<form class="sample-form" action="/usuarios" method="post">
<input type="hidden" name="sesion" value="{escape(token, quote=True)}">
<input type="hidden" name="accion" value="cargo">
<label>Cuenta{users}</label><label>Cargo para el informe{jobs}</label>
<div class="wide"><button type="submit">Asignar cargo</button></div>
</form></section>
<section class="module"><h2>Diseños de mezcla</h2>
<form class="sample-form" action="/usuarios" method="post">
<input type="hidden" name="sesion" value="{escape(token, quote=True)}">
<input type="hidden" name="accion" value="diseno">
{design_code_fields({})}
{dose_fields({})}
<div class="wide"><button type="submit">Crear diseño de mezcla</button></div>
</form><ul>{designs}</ul></section>
"""


def sample_report(sample_id, issued_by=""):
    with connect(SAMPLES_DB) as db:
        row = db.execute("""
            SELECT sample_date, sample_time, remision, elemento, slump, observaciones, photo, username, metadata
            FROM samples WHERE id = ? AND deleted_at IS NULL
        """, (sample_id,)).fetchone()
        if row is None:
            return None
        day, hour, remision, element, reading, notes, photo, username, raw_metadata = row
        metadata = json.loads(raw_metadata)
    method, unit = measurement_settings(metadata)[:2]
    specified = sample_field_label("objetivo", metadata) if metadata.get("objetivo") else ""
    fields = [
        ("Nombre de la muestra", element_identification(element, metadata)),
        ("Diseño de mezcla", metadata.get("mezcla") or "Sin consignar"),
        ("Tipo de registro", concrete_record_type(metadata)),
        ("Responsable del registro", record_designation(metadata, username)),
    ]
    for key, label in (
        ("tipo_concreto", "Tipo de concreto"), ("resistencia", "Resistencia de diseño"),
        ("codigo_muestra", "Código de muestra"), ("lote", "Lote o bache"),
    ):
        if metadata.get(key):
            value = CONCRETE_TYPES.get(metadata[key], (metadata[key], ""))[0] if key == "tipo_concreto" else metadata[key]
            fields.append((label, value))
    if calculation := extension_calculation(reading, metadata):
        fields.append(("Extensión promedio", calculation))
    if metadata.get("lectura_verificada") == "si":
        fields.append(("Lectura fotográfica", "Confirmada en campo · Referencia de " + TAPE_MARKS[metadata["escala_mm"]]))
    fields.extend(("Alerta de resistencia", message) for message in sample_alerts(metadata))
    fields.extend(additional_test_results(metadata))
    def figure(key, label, source):
        href = evidence_path(sample_id, key, source)
        i = {"foto":1,"foto_extension":2}.get(key)
        if i and diameter_label(metadata,i):
            label += " · " + diameter_label(metadata,i)
        if i and metadata.get(f"linea{i}"):
            image = marked_photo(href,metadata[f"linea{i}"],diameter_label(metadata,i),result_state(concrete_comparison(reading,metadata)))
        elif label == "Foto de asentamiento" and metadata.get("marca_foto"):
            image = marked_photo(href, metadata["marca_foto"], measured_label(reading, metadata),
                                 result_state(concrete_comparison(reading, metadata)))
        else:
            image = f'<img src="{escape(href, quote=True)}" decoding="async" alt="{escape(label)}">'
        return (f'<figure><a href="{href}" target="_blank" rel="noopener" title="Ampliar foto">{image}</a>'
                f'<figcaption>{escape(label)}</figcaption></figure>')

    evidence = "".join(
        figure(key, label, source) for key, label, source in sample_photos(photo, metadata) if source
    )
    standards = norm_summary(metadata)
    concept = concrete_analysis(reading, metadata)
    signature = admin_report_signature(issued_by)
    signature_img = f'<img class="report-signature-image" src="{escape(signature, quote=True)}" alt="Firma del administrador">' if signature else ""
    signer = "".join(f"<p>{escape(line)}</p>" for line in REPORT_SIGNER_LINES)
    return f"""
<div class="report-actions"><a href="/concreto/registros?fecha={escape(day, quote=True)}">Volver al historial</a>
<button type="button" onclick="window.print()">Imprimir / guardar PDF</button></div>
<article class="module sample-report" id="informe">
<div class="report-heading"><div>
<h2>Informe individual de {escape(method.lower())}</h2>
<p>{escape(metadata.get('obra') or 'Obra sin consignar')}</p>
<p>Fecha: {display_co(day)} &nbsp; Hora: {display_co(hour)} · Remisión {escape(remision)}</p>
</div><div class="report-id">{loconstruimos_logo("report-logo")}<b>Registro {sample_id:05d}</b></div></div>
<div class="report-summary">
{element_silhouette(metadata["tipo_elemento"]) if metadata.get("tipo_elemento") in ("cimentacion", "columna_pantalla") else ""}
<div><span>Valor medido</span><p class="reading">{result_html(reading, metadata)}</p></div>
<div><span>Valor especificado</span><b>{escape(f"{specified} {unit}" if specified else "Sin consignar")}</b></div>
</div>
{report_fields(fields)}
<div class="sample-report-concept"><h3>Concepto técnico</h3><p>{escape(concept)}</p>
{f'<p><b>Observaciones de campo.</b> {escape(notes)}</p>' if notes else ''}
{f'<p><b>Normas.</b> {escape(standards)}</p>' if standards else ''}</div>
{f'<div class="sample-report-photos">{evidence}</div>' if evidence else ''}
<footer class="sample-report-signature" aria-label="Firma y responsable del informe">
{signature_img}<div class="report-signature-line">Firma</div>{signer}
</footer>
</article>
<script>
(() => {{
  const report = document.getElementById('informe');
  window.addEventListener('beforeprint', () => {{
    report.style.removeProperty('--sample-print-scale');
    report.classList.add('measure-print');
    const ruler = document.createElement('div');
    ruler.style.cssText = 'height:137mm;position:absolute;visibility:hidden;pointer-events:none';
    document.body.append(ruler);
    const limit = ruler.getBoundingClientRect().height;
    const height = report.getBoundingClientRect().height;
    ruler.remove();
    report.classList.remove('measure-print');
    report.style.setProperty('--sample-print-scale', Math.min(1, limit / Math.max(1, height)));
  }});
  window.addEventListener('afterprint', () => report.style.removeProperty('--sample-print-scale'));
}})();
</script>
"""


EQUIPMENT_DB = DATA_DIR / "equipos.sqlite3"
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


def inspection_format_code(key):
    if key in PRE_FORMATS:
        return PRE_FORMATS[key][0]
    return DOC_CODES.get(key, "")

def inspection_code(key):
    code = inspection_format_code(key)
    if key == "domat":
        return code + "-V01"
    return code + " · V01" if code else ""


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
    for commands in pages:
        commands.append(pdf_text(305, 34, "Consolidado SST", 8, "F2"))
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
            ("Fecha", "", when),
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
    if inspection_code(key):
        header_fields.setdefault("Formato", inspection_code(key))
    return checklist_pdf(machine, identifier, sections, matrix_sections=grouped.keys(),
                         compact=compact, inspection_signature=signature,
                         signature_image=pdf_jpeg(signature_photo) if user == ADMIN_USERNAME and signed_at and signature_photo else None,
                         single_page=key=="domat" or key in HAND_CATALOG, inspection_header=header_fields, batch=batch)


def pdf_text(x, y, value, size=9, font="F1", color="0.27 0.13 0.03"):
    encoded = display_co(value).encode("cp1252", errors="replace")
    safe = encoded.replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)")
    return f"{color} rg BT /{font} {size} Tf {x} {y} Td (".encode() + safe + b") Tj ET"


LOCONSTRUIMOS_LOGO_BASE64 = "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"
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
    if kind=="viga" and meta.get("ejes_viga"):
        points=[(ord(c[0]),int(c[1:])) for c in beam_axes(meta["ejes_viga"])]
        panels=[]
        start=0
        while start<len(points):
            stop=start+1
            while stop<len(points):
                test=points[start:stop+1]
                if len({a for a,n in test})>5 or len({n for a,n in test})>11:
                    break
                stop+=1
            path=points[start:stop]
            panels.append((kind,plan_axes({a for a,n in path},5),plan_axes({n for a,n in path},11),set(),set(),path))
            if stop==len(points): break
            start=stop-1
        return panels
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
    if kind=="viga" and isinstance(points,list):
        caption="Ejes de la viga"
        for (a,n),(b,m) in zip(points,points[1:]):
            yield f"q {PLAN_ORANGE} RG 5 w {xs[n]} {ys[a]} m {xs[m]} {ys[b]} l S Q".encode()
        for a,n in points:
            yield f"q {PLAN_INK} rg {plan_circle(xs[n],ys[a],3)} f Q".encode()
        points=[]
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
    equipment=display_co(equipment)
    sections=[(title,[tuple(display_co(v) if isinstance(v,str) else v for v in row) for row in rows]) for title,rows in sections]
    cards = cards or {}
    card_statuses = card_statuses or {}
    fundida = identifier is None
    resistance_report = resistance_chart is not None
    report_title = ("Informe de resistencias" if resistance_report else "Informe ejecutivo de obra" if executive else
                    "Informe diario de fundida" if fundida else INSPECTION_TITLE)
    if claim: report_title=CLAIM_TITLE
    format_code = (inspection_header or {}).get("Formato", "")
    if fundida:
        format_code = ""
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
                *([pdf_text(351, 821, format_code, 9, "F2")] if format_code else []),
                b"q 34 0 0 34 521 801 cm /CRLogo Do Q" if REPORT_CTR.get() else b"q 96 0 0 29 459 804 cm /CRLogo Do Q",
            ]
            pages.append(commands)
            y = 783
            return
        commands = [
            b"1 1 1 rg 0 0 595 842 re f",
            b"1 0.94 0.84 rg 0 736 595 106 re f",
            b"0.95 0.49 0.04 rg 0 837 595 5 re f",
            *([pdf_text(463, 824, "CONTROL DE CALIDAD" if not fundida else "CÓDIGO DE FORMATO", 8, "F2", "0.48 0.22 0.03"), pdf_text(462, 810, format_code, 11 if not fundida else 10, "F2")] if format_code else []),
            *([pdf_text(40, 742, ("Obra · " + inspection_header["Proyecto / obra"])[:64], 9, "F2")] if inspection_header and "Proyecto / obra" in inspection_header else []),
            pdf_text(40, 812, "GESTIÓN DE OBRA", 10, "F2", "0.48 0.22 0.03"),
            pdf_text(40, 783, report_title, 16 if claim else 23, "F2", "0.27 0.13 0.03"),
            pdf_text(40, 758, equipment, min(12,round(650/max(1,len(equipment)),2)), "F1", "0.27 0.13 0.03"),
            *([pdf_text(40, 743, f"Responsable técnico: {FUNDIDA_ENGINEER}", 9, "F1", "0.48 0.22 0.03")] if fundida and not executive else []),
            pdf_text(250 if format_code else 359, 810, "CONCRETO" if resistance_report else "OBRA" if executive else "CONCRETO" if fundida else f"REGISTRO {identifier:05d}", 9, "F2", "0.27 0.13 0.03"),
            b"q 58 0 0 58 495 745 cm /CRLogo Do Q" if REPORT_CTR.get() else f"q 120 0 0 {120 * LOCONSTRUIMOS_LOGO_SIZE[1] / LOCONSTRUIMOS_LOGO_SIZE[0]:.2f} 435 761 cm /CRLogo Do Q".encode(),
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

    def draw_evidence(photos, height, mark, measured, status, left_edge=40, total_width=515, daily_grid=False):
        nonlocal y
        commands.append(f"{alternate} rg {left_edge} {y-height} {total_width} {height} re f".encode())
        for index, (label, photo, href) in enumerate(photos):
            column_width = total_width / len(photos)
            x, top, cell_height = left_edge + index * column_width, y, height
            if len(photos) == 4:
                column_width, cell_height = total_width / 2, height / 2
                x, top = left_edge + (index % 2) * column_width, y - (index // 2) * cell_height
            elif not daily_grid and stack_secondary(photos):
                if index == 0:
                    column_width = 312
                else:
                    column_width, cell_height = 203, height / 2
                    x, top = 352, y - (index - 1) * cell_height
            if daily_grid:
                commands.append(f"q {border} RG .45 w {x} {top-cell_height} {column_width} {cell_height} re S Q".encode())
            line, caption = mark.get(label, (None,"")) if isinstance(mark,dict) else ((mark,measured) if label == "Foto de asentamiento" else (None,""))
            heading_text = label if not caption or label=="Foto de asentamiento" else label.replace("Extensión · ","") + " · " + caption
            if daily_grid:
                heading_text = heading_text.replace("Foto de asentamiento", "Asentamiento").replace("Foto de temperatura", "Temperatura").replace("Foto del contenido de aire", "Contenido de aire").replace("Foto de extensión", "Extensión")
            commands.append(pdf_text(x + 8, top - 13, heading_text, 8 if daily_grid else 9, "F2"))
            image_height = min(cell_height - 27, (column_width - 16) * photo[2] / photo[1])
            base = top - cell_height + 7 + (cell_height - 27 - image_height) / 2
            left, bottom, w, h = add_page_image(photo, x + 8, base, column_width - 16, cell_height - 27)
            if href:
                photo_links.setdefault(len(pages), []).append((left, bottom, left+w, bottom+h, href))
                if not daily_grid or column_width >= 150:
                    commands.append(pdf_text(x + column_width - 40, top - 13, "Ampliar", 7 if daily_grid else 8, "F2", PLAN_ORANGE))
                    photo_links[len(pages)].append((x+column_width-43, top-18, x+column_width-4, top-3, href))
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
        # Helvetica WinAnsi advances, in thousandths of an em, at 10 pt.
        advances = (761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 761, 278, 278, 355, 556, 556, 889, 667, 191, 333, 333, 389, 584, 278, 333, 278, 278, 556, 556, 556, 556, 556, 556, 556, 556, 556, 556, 278, 278, 584, 584, 584, 556, 1015, 667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667, 556, 833, 722, 778, 667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 278, 278, 278, 469, 556, 333, 556, 556, 500, 556, 556, 278, 556, 556, 222, 222, 500, 222, 833, 556, 556, 556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500, 334, 260, 334, 584, 761, 556, 761, 222, 556, 333, 1000, 556, 556, 333, 1000, 667, 333, 1000, 761, 611, 761, 761, 222, 222, 333, 333, 350, 556, 1000, 333, 1000, 500, 333, 944, 761, 500, 667, 278, 333, 556, 556, 556, 556, 260, 556, 333, 737, 370, 556, 584, 333, 737, 333, 400, 584, 333, 333, 333, 556, 537, 278, 333, 333, 365, 556, 834, 834, 834, 611, 667, 667, 667, 667, 667, 667, 1000, 722, 667, 667, 667, 667, 278, 278, 278, 278, 722, 722, 778, 778, 778, 778, 778, 584, 778, 722, 722, 722, 722, 667, 667, 611, 556, 556, 556, 556, 556, 556, 889, 500, 556, 556, 556, 556, 278, 278, 278, 278, 556, 556, 556, 556, 556, 556, 556, 584, 611, 556, 556, 556, 556, 500, 556, 500)
        def lines(text, limit=51100):
            line, used = "", 0
            for word in re.findall(r"\d{2}:\d{2}\s+[ap]\.m\.?|[^\s]+", text.replace("″", '"')):
                widths = [advances[n] for n in word.encode("cp1252","replace")]
                if line and used+278+sum(widths)>limit:
                    yield line, (limit-used)/100/max(1,line.count(" ")) if " " in line else 0
                    line, used = "", 0
                if line:
                    line += " "
                    used += 278
                for char,width in zip(word,widths):
                    if used+width>limit:
                        yield line, 0
                        line, used = "", 0
                    line += char
                    used += width
            if line:
                yield line, 0

        # Free-form technical report: only photographic cells have table borders.
        bottom = 62
        title = ""
        active_record = False
        first_record = True
        body_size, leading, text_limit = 9.9, 11.8, 51300

        def room(height):
            nonlocal y
            if y-height >= bottom:
                return
            start_page()
            if title:
                commands.append(pdf_text(40,y-10,title+"  /  continuación",9,"F2",accent))
                if active_record:
                    commands.append(f"0.86 0.73 0.61 RG .45 w 40 {y-16} m 555 {y-16} l S".encode())
                y -= 22

        def heading_text(label,major=False):
            nonlocal y
            commands.append(pdf_text(40,y-12,label,12 if major else 10,"F2",accent if major else ink))
            y -= 21 if major else 17

        def wrapped(value, limit=text_limit):
            return [line for part in str(value).splitlines() or [""] for line,_ in lines(part,limit)] or [""]

        def paragraph_layout(label,value,important=False,plain=False):
            if plain:
                return [("F1",line) for line in wrapped(value)]
            if important:
                return [("F2",line) for line in wrapped(label,47000)] + [("F1",line) for line in wrapped(value)]
            return [("F1",line) for line in wrapped(f"{label}: {value}")]

        def paragraph(label,value,important=False,color=ink,reserve=0,plain=False):
            nonlocal y
            body=paragraph_layout(label,value,important,plain)
            h=len(body)*leading+3
            if h+reserve <= 630:
                room(h+reserve)
            else:
                room(min(3,len(body))*leading+4)
            for i,(font,line) in enumerate(body):
                rest=len(body)-i
                room(min(2,rest)*leading + (reserve if rest<=2 else 0))
                commands.append(pdf_text(40,y-10,line,body_size,font,color if font=="F2" else ink))
                y -= leading
            y -= 3

        def identification_prose(identity):
            # The snapshot fields remain all visible, without cells or truncation.
            values=dict(identity)
            element=values.get("Identificación del elemento","Sin identificar")
            axes=values.get("Ejes y localización","Sin ejes consignados")
            kind=values.get("Tipo de concreto","Sin tipo consignado")
            design=values.get("Código del diseño","Sin diseño consignado")
            strength=values.get("Resistencia de diseño","No consignada en el registro")
            remision=values.get("Remisión","Sin remisión consignada")
            first=(f"El control corresponde al elemento estructural {element}, localizado en {axes}." if
                   element!="Sin identificar" and axes!="Sin ejes consignados" else f"Elemento estructural: {element}. Localización: {axes}.")
            second=(f"Se consignó concreto tipo {kind}, con diseño {design} y resistencia especificada de {strength}." if
                    kind!="Sin tipo consignado" and design!="Sin diseño consignado" and strength!="No consignada en el registro" else
                    f"Tipo de concreto: {kind}. Diseño: {design}. Resistencia especificada: {strength}.")
            third=f"El control se vincula a la remisión {remision}." if remision!="Sin remisión consignada" else "No se consignó un número de remisión."
            return " ".join((first,second,third)),values.get("Trazabilidad de la mezcla","")

        def compact_location(top,height,panel):
            kind,letters,numbers,rows,cols,points=panel
            label=CONCRETE_ELEMENTS.get(kind,CONCRETE_ELEMENTS["otro"])[0]
            commands.append(pdf_text(48,top-12,label,9,"F2",PLAN_INK))
            commands.extend(element_perspective(kind,top-15,97))
            bottom_y=top-height
            if letters or numbers:
                cx,cy=132,bottom_y+30
                if letters:
                    commands.append(f"q {PLAN_INK} RG .65 w [5 2] 0 d 75 {cy} m 190 {cy} l S Q".encode())
                    commands.append(pdf_text(58,cy-3,chr(letters[0]),8,"F2",PLAN_INK))
                if numbers:
                    commands.append(f"q {PLAN_INK} RG .65 w [5 2] 0 d {cx} {cy-14} m {cx} {cy+16} l S Q".encode())
                    commands.append(pdf_text(cx-3,cy+20,str(numbers[0]),8,"F2",PLAN_INK))
                if letters and numbers:
                    commands.append(f"{PLAN_ORANGE} rg {cx-3} {cy-3} 6 6 re f".encode())
                commands.append(pdf_text(48,bottom_y+5,"Esquema de ejes sin escala",7.5,"F1",PLAN_INK))
            else:
                commands.append(pdf_text(48,bottom_y+15,"Ejes no consignados",8,"F1",PLAN_INK))

        identity_labels={"Identificación del elemento","Ejes y localización","Tipo de concreto",
                         "Resistencia de diseño","Código del diseño","Remisión","Trazabilidad de la mezcla"}
        for title,rows in sections:
            status,metric,measured,mark=card_statuses.get(title,("","","",None))
            photos=cards.get(title,[])
            panels=location_panels(diagrams[title]) if diagrams and title in diagrams else []
            active_record=bool(status)
            if not active_record:
                paragraphs=[(label,value) for label,_,value in rows]
                first_height=len(paragraph_layout(*paragraphs[0],True))*leading+4 if paragraphs else 0
                if y-22-min(first_height,100)<bottom:
                    start_page()
                heading_text(title,major=True)
                for i,(label,value) in enumerate(paragraphs):
                    reserve=(107 if signature_image else 86)+4 if title.endswith("Seguimiento y cierre") and i==len(paragraphs)-1 else 0
                    paragraph(label,value,important=title.startswith("03 ·"),reserve=reserve,
                              plain=label in {"Jornada","Objeto de la evaluación","Desempeño de consistencia","Alcance de la decisión"})
                y -= 5
                continue

            identity=[(label,value) for label,_,value in rows if label in identity_labels]
            technical=[(label,value) for label,_,value in rows if label not in identity_labels]
            identification,traceability=identification_prose(identity)
            combined=(len(panels)==1 and len(panels[0][1])<=1 and len(panels[0][2])<=1 and 1<=len(photos)<=2)
            panel_size=124 if len(panels)==1 and len(panels[0][1])<=1 and len(panels[0][2])<=1 else PLAN_HEIGHT
            photo_height=min(evidence_height(photos),(190,180,172,216)[len(photos)-1]) if photos else 0
            visual_height=max(170,photo_height) if combined else 0
            opening=42+min(len(wrapped(identification)),6)*leading+4+(21 if first_record else 0)
            if y-opening<bottom:
                start_page()
            if first_record:
                heading_text("04 · Evaluación individual de los ensayos",major=True)
                first_record=False
            # No filled bands or grids around the technical text: headings,
            # white space and a thin rule establish the document hierarchy.
            commands.append(f"0.84 0.70 0.57 RG .5 w 40 {y} m 555 {y} l S".encode())
            commands.append(pdf_text(40,y-14,title,11.5,"F2",accent))
            y -= 22
            measured=measured.replace("″",'"')
            numeric_state={"Dentro del intervalo":"Conforme con el criterio numérico",
                           "Fuera del intervalo":"Fuera del criterio numérico"}.get(status,"Pendiente de criterio comparable")
            commands.append(pdf_text(40,y-11,f"{metric} medido: {measured}  ·  {numeric_state}",10.3,"F2",color_for_result(status)))
            y -= 19
            paragraph("",identification,plain=True)
            if traceability:
                paragraph("Datos complementarios de trazabilidad",traceability)

            # Technical discussion is prose; the individual status and thermal
            # evaluation remain explicit and do not imply structural acceptance.
            result_labels=("Concepto técnico de consistencia","Determinación de la extensión","Método de lectura",
                           "Condiciones observadas","Comportamiento respecto del control precedente")
            result_rows=[(label,value) for label,value in technical if label in result_labels or label.startswith("Análisis térmico · ") or
                         label in {name for _,name in OTHER_TEST_FIELDS}]
            first_results=sorted(result_rows,key=lambda x: (0 if x[0]=="Concepto técnico de consistencia" else 1 if x[0].startswith("Análisis térmico") else 2))
            for label,value in first_results:
                temp=label.startswith("Análisis térmico · ")
                color=TEMP_COLORS.get(label.removeprefix("Análisis térmico · "),ink) if temp else color_for_result(status) if label=="Concepto técnico de consistencia" else ink
                paragraph(label,value,important=temp or label=="Concepto técnico de consistencia",color=color)

            # Entire photographic grids and each scheme stay intact on a page.
            if combined:
                room(17+visual_height+5)
                heading_text("Localización esquemática y registro fotográfico")
                compact_location(y,visual_height,panels[0])
                draw_evidence(photos,visual_height,mark,measured,status,left_edge=220,total_width=335,daily_grid=True)
                y -= 5
            else:
                for i,panel in enumerate(panels):
                    room(17+panel_size+4)
                    heading_text("Localización esquemática del elemento" if not i else "Detalle complementario de ejes")
                    commands.extend(location_drawing(y,panel_size,*panel))
                    y -= panel_size+4
                if photos:
                    room(17+photo_height+5)
                    heading_text("Registro fotográfico de los ensayos efectuados")
                    draw_evidence(photos,photo_height,mark,measured,status,daily_grid=True)
                    y -= 5

            remainder=[(label,value) for label,value in technical if (label,value) not in result_rows]
            for label,value in remainder:
                integrated=label.startswith("Concepto integrado · ")
                integrated_color=("0.73 0.06 0.11" if "Desviación" in label else
                                  "0.65 0.35 0.02" if "Vigilancia" in label or "pendiente" in label else
                                  "0.05 0.44 0.24") if integrated else ink
                paragraph(label,value,important=integrated,color=integrated_color)
            y -= 6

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
    return assemble_pdf(pages, photo_pages, photo_links, resistance_report, executive, fundida, signature_image, border, format_code=format_code)


def assemble_pdf(pages, photo_pages, photo_links, resistance_report, executive, fundida, signature_image, border, moisture_letter=False, format_code=""):
    objects = [
        b"<< /Type /Catalog /Pages 2 0 R >>",
        b"",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>",
    ]
    logo = CTR_JPEG if REPORT_CTR.get() else BRAND_JPEG
    logo_width, logo_height = (320,320) if REPORT_CTR.get() else LOCONSTRUIMOS_LOGO_SIZE
    logo_id = len(objects) + 1
    logo_header = (f"<< /Type /XObject /Subtype /Image /Width {logo_width} /Height {logo_height} "
                   f"/ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length {len(logo)} >>")
    objects.append(logo_header.encode() + b"\nstream\n" + logo + b"\nendstream")
    page_ids = []
    for page_number, commands in enumerate(pages, 1):
        if not moisture_letter:
            commands.append(f"{border} RG 40 49 m 555 49 l S".encode())
            commands.append(pdf_text(40, 34, "Gestión de Obra · Seguimiento de resistencias" if resistance_report else "Gestión de Obra · Seguimiento ejecutivo" if executive else "Gestión de Obra · Control de concreto" if fundida else "Gestión de Obra · Registro de equipos", 8))
            commands.append(pdf_text(483, 34, f"Página {page_number} / {len(pages)}", 8))
        if REPORT_CTR.get():
            commands=[report_colors(command) for command in commands]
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
            f"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {'612 '+str(moisture_letter) if moisture_letter else '595 842'}] {annotations} "
            f"/Resources << /Font << /F1 3 0 R /F2 4 0 R >> {xobjects} {transparency} >> /Contents {page_id + 1} 0 R >>".encode()
        )
        objects.append(f"<< /Length {len(stream)} /Filter /FlateDecode >>\nstream\n".encode() + stream + b"\nendstream")
    objects[1] = f"<< /Type /Pages /Kids [{' '.join(page_ids)}] /Count {len(page_ids)} >>".encode()
    output = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
    if format_code:
        output.extend(f"% Formato: {format_code}\n".encode("utf-8"))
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
        fields_data = {"Proyecto / obra": WORK_SITE, "Formato": inspection_code(key)}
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
<div>Fecha: <strong id="clock">{display_co(now[:10])}  Hora: {display_co(now[11:])}</strong><br>Al firmar se registra la hora del servidor. Solo el administrador puede corregir o eliminar el registro.</div>
<script>(()=>{{const start=performance.now(),base=Date.parse("{now.replace(' ','T')}-05:00");setInterval(()=>document.getElementById('clock').textContent=displayCO(new Date(base+performance.now()-start-18000000).toISOString().slice(0,16).replace('T','  Hora: ')),1000)}})()</script>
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
            registered = local_timestamp()[:10]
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
        day = local_timestamp()[:10]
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
        return f'<span class="gantt-bar {cls}" style="left:{offset:.5f}%;width:{width:.5f}%" title="{escape(display_co(caption), quote=True)}"></span>'
    ticks = sorted({round((span - 1) * i / 4) for i in range(5)})
    labels = "".join(
        f'<span style="left:{offset/max(span-1,1)*100:.5f}%">{(first+timedelta(days=offset)):%d/%m/%Y}</span>'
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



STEEL_DB = DATA_DIR / "acero.sqlite3"
STEEL_ELEMENTS = ("Cimentación / zapatas", "Vigas de cimentación", "Pedestales", "Columnas", "Pantallas", "Vigas", "Losas y placas", "Escaleras", "Muros estructurales")
STEEL_ITEMS = ("Diámetro y calidad según planos", "Cantidad y distribución de barras", "Separación entre barras y estribos", "Longitud y ubicación de traslapos", "Ganchos, dobleces y anclajes", "Recubrimiento y separadores", "Confinamiento, estribos y amarres", "Limpieza del acero", "Estabilidad de la armadura y distancias a formaleta")
STEEL_TECH_FIELDS = (
    ("plano_ref", "Plano / detalle estructural", "text"),
    ("acero_calidad", "Calidad / grado del acero", "text"),
    ("barra_diametro", "Diámetro de barras principales (mm)", "number"),
    ("barra_cantidad_diseno", "N.º de barras según diseño", "number"),
    ("barra_cantidad_instalada", "N.º de barras instaladas", "number"),
    ("barra_longitud", "Longitud de barras (m)", "number"),
    ("barra_separacion", "Separación entre barras (cm)", "number"),
    ("fleje_diametro", "Diámetro de flejes / estribos (mm)", "number"),
    ("fleje_cantidad_diseno", "N.º de flejes según diseño", "number"),
    ("fleje_cantidad_instalada", "N.º de flejes instalados", "number"),
    ("fleje_largo", "Dimensión larga del fleje (cm)", "number"),
    ("fleje_ancho", "Dimensión corta del fleje (cm)", "number"),
    ("fleje_separacion", "Separación de flejes (cm)", "number"),
    ("refuerzo_adicional", "Refuerzos adicionales: diámetro, cantidad y ubicación", "text"),
    ("traslapo_longitud", "Longitud de traslapo (cm)", "number"),
    ("anclaje_longitud", "Longitud de anclaje / gancho (cm)", "number"),
    ("recubrimiento", "Recubrimiento medido (cm)", "number"),
    ("cantidad_diseno", "Cantidad total según diseño (kg o unidades)", "number"),
    ("cantidad_instalada", "Cantidad total instalada (kg o unidades)", "number"),
    ("traslado_origen", "Traslado de acero: origen", "text"),
    ("traslado_destino", "Traslado de acero: destino", "text"),
    ("traslado_cantidad", "Cantidad de acero trasladada (kg o unidades)", "number"),
    ("traslado_detalle", "Detalle de traslado / reubicación", "text"),
)

STEEL_COMPARISONS = (
    ("cota", "Cota de nivel (m)", "tolerance"),
    ("ancho", "Ancho de sección (cm)", "tolerance"),
    ("alto", "Altura / espesor (cm)", "tolerance"),
    ("diametro", "Diámetro de acero principal (mm)", "equal"),
    ("cantidad", "Cantidad de barras principales", "equal"),
    ("separacion", "Separación de barras (cm)", "tolerance"),
    ("estribo", "Diámetro de estribos (mm)", "equal"),
    ("fleje", "Separación de estribos (cm)", "max"),
    ("traslapo", "Longitud de traslapo (cm)", "min"),
    ("anclaje", "Longitud de anclaje (cm)", "min"),
    ("recubrimiento", "Recubrimiento (cm)", "tolerance"),
    ("superior", "Diámetro acero superior / negativo (mm)", "equal"),
    ("inferior", "Diámetro acero inferior / positivo (mm)", "equal"),
    ("refuerzo", "Longitud de refuerzo adicional (cm)", "min"),
)

def steel_comparison_fields(val):
    rows = []
    for key, label, rule in STEEL_COMPARISONS:
        inputs = []
        for suffix in ("diseno", "medido", "tol"):
            if suffix == "tol" and rule != "tolerance":
                inputs.append("<td>—</td>")
                continue
            name = "cmp_" + key + "_" + suffix
            inputs.append(f'<td><input aria-label="{label} {suffix}" name="{name}" type="number" step="any" value="{val(name)}" style="min-width:90px"></td>')
        name = "cmp_" + key + "_na"
        checked = " checked" if val(name) == "1" else ""
        rows.append(f'<tr><th>{label}</th>{"".join(inputs)}<td><input aria-label="{label} no aplica" type="checkbox" name="{name}" value="1"{checked}></td></tr>')
    return '<div class="wide table-wrap"><table><thead><tr><th>Control</th><th>Plano</th><th>Medido</th><th>Tolerancia ±</th><th>No aplica</th></tr></thead><tbody>' + "".join(rows) + '</tbody></table></div>'

def steel_evaluate_comparisons(field):
    from math import isfinite
    results = []
    for key, label, rule in STEEL_COMPARISONS:
        prefix = "cmp_" + key + "_"
        raw = [field(prefix + x, 40) for x in ("diseno", "medido", "tol")]
        na = field(prefix + "na", 1) == "1"
        state = "pendiente"
        if na:
            if any(raw):
                raise ValueError("No marques No aplica si registraste medidas: " + label)
            state = "na"
        elif raw[0] and raw[1] and (rule != "tolerance" or raw[2]):
            try:
                d, m = [float(x) for x in raw[:2]]
                t = float(raw[2]) if rule == "tolerance" else 0
                if not all(isfinite(x) for x in (d,m,t)) or t < 0 or (key != "cota" and min(d,m)<0):
                    raise ValueError
            except ValueError:
                raise ValueError("Medición inválida: " + label)
            ok = (abs(d-m)<=t+1e-9 if rule=="tolerance" else m==d if rule=="equal" else m>=d if rule=="min" else m<=d)
            state = "cumple" if ok else "no_cumple"
        results.append({"item":label,"resultado":state,"diseno":raw[0],"medido":raw[1],"tolerancia":raw[2]})
    return results

def steel_init():
    with connect(STEEL_DB) as db:
        db.execute("CREATE TABLE IF NOT EXISTS inspections (id INTEGER PRIMARY KEY, day TEXT NOT NULL, username TEXT NOT NULL, element TEXT NOT NULL, axes TEXT NOT NULL, level TEXT NOT NULL, answers TEXT NOT NULL, notes TEXT NOT NULL, corrections TEXT NOT NULL, status TEXT NOT NULL, technical TEXT NOT NULL DEFAULT '{}')")
        cols = {row[1] for row in db.execute("PRAGMA table_info(inspections)").fetchall()}
        if "technical" not in cols:
            db.execute("ALTER TABLE inspections ADD COLUMN technical TEXT NOT NULL DEFAULT '{}'")

def steel_page(token, username, saved=False, error="", form=None):
    steel_init()
    form = form or {}
    def val(k, default=""):
        raw = form.get(k, [default])
        return escape(raw[0] if raw else default, quote=True)
    options = '<option value="">Seleccionar</option>' + ''.join('<option%s>%s</option>' % (' selected' if val("elemento")==e else '',e) for e in STEEL_ELEMENTS)
    checks = []
    for i, item in enumerate(STEEL_ITEMS):
        current = val("item"+str(i))
        opts = ''.join('<option value="%s"%s>%s</option>' % (v,' selected' if current==v else '',label) for v,label in (("","Seleccionar"),("cumple","Cumple"),("no_cumple","No cumple"),("na","No aplica")))
        checks.append('<label class="wide">%s<select name="item%d" required>%s</select></label>' % (item,i,opts))
    activities, _, _ = work_data()
    activity_options = select_options("actividad_id", ((str(a["id"]), a["name"]) for a in activities), val("actividad_id"), blank="Sin actividad asociada")
    tech = []
    for key, label, kind in STEEL_TECH_FIELDS:
        typ = "number" if kind == "number" else "text"
        step = ' step="0.01" min="0"' if kind == "number" else ' maxlength="180"'
        tech.append(f'<label>{label}<input type="{typ}" name="{key}"{step} value="{val(key)}" placeholder="Registrar dato verificado"></label>')
    with connect(STEEL_DB) as db:
        rows = db.execute("SELECT id,day,element,axes,status,username FROM inspections ORDER BY id DESC LIMIT 30").fetchall()
    history = ''.join('<tr><td>%05d</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td><td>%s</td></tr>' % (r[0],escape(r[1]),escape(r[2]),escape(r[3]) or "—",escape(r[4]),escape(r[5])) for r in rows)
    if not history:
        history = '<tr><td colspan="6">Aún no hay inspecciones.</td></tr>'
    return ('<a class="back" href="/obra">← Actividades de Obra</a>' +
      ('<p role="status">Supervisión técnica guardada correctamente.</p>' if saved else '') +
      ('<p class="error" role="alert">%s</p>' % escape(error) if error else '') +
      '<section class="module"><h2>Supervisión técnica de acero de refuerzo</h2>'
      '<p>Control dimensional y cuantitativo del acero instalado frente a planos estructurales y especificaciones aprobadas. Registra únicamente mediciones verificadas; las diferencias deben quedar documentadas antes de liberar el elemento.</p>'
      '<form method="post" action="/obra/acero" class="sample-form">'
      '<input type="hidden" name="sesion" value="'+escape(token,quote=True)+'">'
      '<p class="system-stamp">Fecha de inspección: '+display_co(concrete_today())+' · Generada automáticamente por el sistema</p>'
      '<h3 class="wide">1. Identificación del elemento</h3>'
      '<label>Actividad de obra'+activity_options+'</label>'
      '<label>Revisión del plano<input name="plano_revision" maxlength="80" value="'+val('plano_revision')+'"></label>'
      '<label>Tipo de varilla<input name="tipo_varilla" maxlength="120" value="'+val('tipo_varilla')+'" placeholder="Corrugada, lisa, malla, grado"></label>'
      '<label>Ubicación de traslapos<input name="ubicacion_traslapo" maxlength="180" value="'+val('ubicacion_traslapo')+'"></label>'
      '<label>Elemento<select name="elemento" required>'+options+'</select></label>'
      '<label>Ejes<input name="ejes" maxlength="80" value="'+val("ejes")+'" placeholder="Ej. A1–A3 / 1–2"></label>'
      '<label>Nivel / ubicación<input name="nivel" maxlength="80" value="'+val("nivel")+'"></label>'
      '<div class="wide"><h3>2. Control de barras principales y cantidades</h3></div>'+''.join(tech[:7])+
      '<div class="wide"><h3>3. Control de flejes / estribos</h3></div>'+''.join(tech[7:13])+
      '<div class="wide"><h3>4. Refuerzos, anclajes y recubrimientos</h3></div>'+''.join(tech[13:17])+
      '<div class="wide"><h3>5. Balance de cantidades y traslados</h3><p>Indica la unidad utilizada (kg o unidades) en el campo de cantidades.</p></div>'+''.join(tech[17:])+
      '<h3 class="wide">6. Comparación dimensional contra planos aprobados</h3><p class="wide">Ingrese tolerancias del proyecto; no se presuponen valores normativos. Marque No aplica únicamente cuando corresponda. El resultado no constituye autorización de fundida.</p>'+steel_comparison_fields(val)+
      '<fieldset class="wide sample-group"><legend>7. Verificación técnica contra planos</legend>'+''.join(checks)+'</fieldset>'
      '<label class="wide">Observaciones técnicas / diferencias encontradas<textarea name="observaciones" maxlength="3000">'+val("observaciones")+'</textarea></label>'
      '<label class="wide">Correcciones ejecutadas / acciones pendientes<textarea name="correcciones" maxlength="3000">'+val("correcciones")+'</textarea></label>'
      '<div class="wide"><button type="submit">Guardar supervisión técnica</button></div></form></section>'
      '<section class="module"><h2>Historial de supervisiones</h2><div class="table-wrap"><table><thead><tr><th>N.º</th><th>Fecha</th><th>Elemento</th><th>Ejes</th><th>Resultado</th><th>Responsable</th></tr></thead><tbody>'+history+'</tbody></table></div></section>')

def save_steel(form, username):
    def field(key, limit, required=False):
        values=form.get(key,[""])
        value=values[0].strip() if values else ""
        if len(value)>limit or (required and not value):
            raise ValueError("Completa los campos obligatorios de la supervisión.")
        return value
    day=local_timestamp()[:10]
    element=field("elemento",80,True)
    if element not in STEEL_ELEMENTS:
        raise ValueError("Selecciona un elemento válido.")
    axes,level=field("ejes",80),field("nivel",80)
    answers=[]
    for i,item in enumerate(STEEL_ITEMS):
        state=field("item"+str(i),12,True)
        if state not in ("cumple","no_cumple","na"):
            raise ValueError("Selecciona un resultado para cada punto.")
        answers.append({"item":item,"resultado":state})
    technical={}
    for key,label,kind in STEEL_TECH_FIELDS:
        value=field(key,180)
        if kind=="number" and value:
            try:
                number=float(value.replace(",","."))
                if number<0:
                    raise ValueError
            except ValueError:
                raise ValueError(f"El dato «{label}» debe ser un número igual o mayor que cero.")
            technical[key]=number
        else:
            technical[key]=value
    activity_id=field("actividad_id",20)
    if activity_id:
        activities, _, _ = work_data()
        if not any(str(a["id"])==activity_id for a in activities):
            raise ValueError("Actividad de obra inválida.")
    for key in ("actividad_id","plano_revision","tipo_varilla","ubicacion_traslapo"):
        technical[key]=field(key,180)
    comparisons=steel_evaluate_comparisons(field)
    technical["comparaciones"]=comparisons
    answers.extend(comparisons)
    notes,corrections=field("observaciones",3000),field("correcciones",3000)
    status="NO CUMPLE" if any(x["resultado"]=="no_cumple" for x in answers) else ("PENDIENTE" if any(x["resultado"]=="pendiente" for x in answers) or not technical.get("plano_ref") or not technical.get("tipo_varilla") or not any(x["resultado"]=="cumple" for x in comparisons) else "CUMPLE")
    if technical.get("barra_cantidad_diseno") is not None and technical.get("barra_cantidad_instalada") is not None and technical.get("barra_cantidad_diseno") != "" and technical.get("barra_cantidad_instalada") != "" and technical["barra_cantidad_diseno"] != technical["barra_cantidad_instalada"]:
        status="NO CUMPLE"
    if technical.get("fleje_cantidad_diseno") is not None and technical.get("fleje_cantidad_instalada") is not None and technical.get("fleje_cantidad_diseno") != "" and technical.get("fleje_cantidad_instalada") != "" and technical["fleje_cantidad_diseno"] != technical["fleje_cantidad_instalada"]:
        status="NO CUMPLE"
    with connect(STEEL_DB) as db:
        db.execute("INSERT INTO inspections(day,username,element,axes,level,answers,notes,corrections,status,technical) VALUES(?,?,?,?,?,?,?,?,?,?)",(day,username,element,axes,level,json.dumps(answers,ensure_ascii=False),notes,corrections,status,json.dumps(technical,ensure_ascii=False)))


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
<a class="card" href="/obra/acero" style="min-height:auto;background:linear-gradient(110deg,#fff2dd,white);gap:8px"><strong style="font-size:1.35rem;color:#9f4000">Supervisión técnica de acero y estructuras →</strong><span>Verifica armaduras, cotas, traslapos y refuerzos contra planos aprobados.</span></a>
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
<p class="system-stamp">Fecha de registro: {display_co(current)} · Asignada automáticamente por el sistema</p>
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
<p class="system-stamp">Fecha del corte: {display_co(current)} · Asignada automáticamente por el sistema</p>
<label>Cantidad ejecutada<input name="cantidad_ejecutada" inputmode="decimal" maxlength="18" required></label>
<label class="wide">Observaciones<textarea name="observaciones" maxlength="1500" rows="2"></textarea></label>
<div class="wide"><button type="submit"{' disabled' if not activities else ''}>Guardar corte</button></div></form>
</section>
<section class="module" id="novedad-form"><h2>Registrar novedad</h2>
<form action="/obra/novedad" method="post" class="sample-form">{csrf}
<input type="hidden" name="solicitud" value="{token_urlsafe(20)}">
<p class="system-stamp">Fecha de la novedad: {display_co(current)} · Asignada automáticamente por el sistema</p>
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
    concrete, equipment = [], []
    if issued_by == ADMIN_USERNAME:
        with connect(SAMPLES_DB) as db:
            concrete = db.execute("""
                SELECT id,sample_date,sample_time,remision,elemento,slump,observaciones,json_remove(metadata,'$.foto_extension','$.foto_aire','$.foto_temperatura')
                FROM samples WHERE sample_date BETWEEN ? AND ? AND deleted_at IS NULL
                ORDER BY sample_date,sample_time,id
            """, (start,end)).fetchall()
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
        ("Registros del periodo", "", f"{len(period_cuts)} cortes, {len(period_events)} novedades de Obra y {len(concrete)} mediciones de concreto."),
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
    concrete_rows = []
    concrete_flags = 0
    for identifier, day, hour, remision, element, reading, notes, raw in concrete:
        metadata = json.loads(raw)
        comparison = concrete_comparison(reading, metadata)
        concrete_flags += comparison == "Fuera del intervalo"
        unit = measurement_settings(metadata)[1]
        detail = f"{element_identification(element, metadata)} · {measurement_label(reading, metadata)} {unit} · {comparison}."
        extras = [f"Remisión {remision}" if remision else "", metadata.get("mezcla", ""),
                  notes, guided_concept(metadata, comparison)]
        tests = additional_test_results(metadata)
        if tests:
            extras.append(" · ".join(f"{label}: {value}" for label, value in tests))
        concrete_rows.append((f"Concreto {identifier:05d} · {day} {hour}", "", " ".join([detail, *filter(None, extras)])))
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
    conclusions = [("Balance de seguimiento", "", f"{len(delayed)} actividades rezagadas o vencidas al cierre, {concrete_flags} lecturas de concreto fuera del intervalo y {open_alerts} alertas críticas de equipos vigentes.")]
    if delayed:
        conclusions.append(("Actividades rezagadas o vencidas", "", " · ".join(delayed)))
    conclusions.extend(("Concepto de seguimiento", "", WORK_CONCEPTS[code][1]) for code in concepts)
    if note:
        conclusions.append(("Concepto adicional", "", note))
    sections = [
        ("01 · Resumen ejecutivo", summary),
        ("02 · Obra: programación y cortes", work_rows or [("Actividades", "", "Sin actividades programadas.")]),
        ("03 · Concreto: ensayos y novedades", concrete_rows or [("Registros", "", "Sin ensayos de concreto en el periodo.")]),
        ("04 · Equipos: inspecciones y novedades", equipment_rows or [("Registros", "", "Sin inspecciones ni alertas aplicables al periodo.")]),
        ("05 · Novedades de Obra", event_rows or [("Registros", "", "Sin novedades de Obra en el periodo.")]),
        ("06 · Concepto ejecutivo y seguimiento", conclusions),
    ]
    if issued_by != ADMIN_USERNAME:
        summary[1:3] = [("Registros del periodo","",f"Cortes registrados: {len(period_cuts)}. Novedades de obra: {len(period_events)}.")]
        conclusions[0] = ("Balance de obra","",f"Actividades rezagadas o vencidas al cierre: {len(delayed)}.")
        sections = sections[:2]+[("03 · Novedades de obra",sections[4][1]),("04 · Seguimiento",conclusions)]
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


def script_asset(tag):
    js = tag.strip().removeprefix("<script>").removesuffix("</script>")
    url = public_asset("js", "text/javascript; charset=utf-8", js.encode())
    return f'<script src="{url}"></script>'


BRAND_JPEG = b64decode(LOCONSTRUIMOS_LOGO_BASE64)
BRAND_URL = public_asset("jpg", "image/jpeg", BRAND_JPEG, False)
CTR_JPEG = b64decode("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")
CTR_URL = public_asset("webp","image/webp",b64decode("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"),False)
THEME = """@media screen {
body.app-screen,body.login-screen{background:linear-gradient(145deg,#ffead0,#ffffff 55%,#fff3e5);min-height:100vh;color:#362718}
body header{background:#fff;color:#443323;border-bottom:3px solid #f79400;padding-block:.45rem}
body header .site-brand{color:#443323}
body .site-brand .site-logo,body .login-brand .site-logo{aspect-ratio:1;object-fit:contain;background:white;width:clamp(78px,14vw,105px);height:auto}
body .login-brand .site-logo{width:min(44vw,175px)}
body .login-brand{flex-direction:column;gap:.4rem}
body .login-shell{border-top-color:#f79400}
body .card{border-color:#f0d8be;box-shadow:0 6px 18px #78410910}
body .card-art{background:linear-gradient(140deg,#ffe8c8,#fffaf3)}
body .card-action{background:#fff1de;color:#793a00}
body .card:hover .card-action,body .login-submit{background:#a94600;color:white}
.format-choice{display:flex;flex-wrap:wrap;gap:.45rem 1rem;align-items:center;justify-content:flex-end;padding:.6rem 1rem;background:#fffaf5;border-bottom:1px solid #f4ddc3;color:#653a16}
.format-choice label{display:flex;align-items:center;flex-wrap:wrap;gap:.45rem;font-size:.86rem;font-weight:650;margin:0}
.format-choice select{background:white;color:#542900;font-size:.91rem;width:auto;padding:.4rem .7rem;border:1px solid #e6b17a;border-radius:.6rem;margin:0}
}
body.ctr-output img.format-logo{width:76px!important;height:76px!important;object-fit:contain}
@media print{.format-choice{display:none!important}body:not(.ctr-output) #weights .mh{background:#fff1df;color:#843700}body:not(.ctr-output) #weights output{background:#fff6ef;color:#893400}body.ctr-output img.format-logo{width:16mm!important;height:16mm!important}}
"""
STYLE_URL = public_asset("css", "text/css; charset=utf-8", (STYLE+THEME).encode())
LOC_STYLE_URL = STYLE_URL
CTR_PRINT_URL = public_asset("css","text/css; charset=utf-8",(blue_css(STYLE)+THEME).encode())
PHOTO_JS = script_asset(PHOTO_SCRIPT)
MIX_JS = script_asset(MIX_PHOTO_SCRIPT)
CLAIM_ASSET = script_asset(CLAIM_JS)
CHART_ASSET = script_asset(STRENGTH_CHART_SCRIPT)


class AppHandler(BaseHTTPRequestHandler):
    def parse_request(self):
        REPORT_CTR.set(False)
        if not super().parse_request():
            return False
        cookies=SimpleCookie()
        try:
            cookies.load(self.headers.get("Cookie",""))
            REPORT_CTR.set("obra_format" in cookies and cookies["obra_format"].value=="ctr")
        except CookieError:
            pass
        return True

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
            body = gzip_compress(body, compresslevel=4, mtime=0)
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
        modification = fullmatch(r"/concreto/(editar|eliminar)/([0-9]{1,18})", path)
        recording = path == "/concreto/asentamientos" or bool(modification)
        strength = path == "/concreto/resistencias"
        work_action = fullmatch(r"/obra/(actividad|corte|novedad|acabados|acero)", path)
        equipment_action = fullmatch(r"/equipos/([a-z-]+)/(inspecciones|cerrar|editar|eliminar)", path)
        if path not in ("/ingresar", "/salir", "/usuarios", "/concreto/disenos", CLAIM_ROUTE, MOISTURE) and not recording and not equipment_action and not work_action and not strength:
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
        if int(length) > (12_000_000 if recording or path==CLAIM_ROUTE else 1_600_000 if path == FINISH_PATH else 800_000 if equipment_action else 120_000 if path == "/usuarios" else 8_000_000 if path == MOISTURE else 16384):
            self.send_error(413)
            return
        if self.headers.get_content_type() != "application/x-www-form-urlencoded":
            self.send_error(415)
            return
        try:
            # El diseño incluye sesión, nombre, resistencia y una entrada por material.
            # El formulario de administración añade el campo de acción.
            limits = {MOISTURE: 1440*14+5, "/concreto/disenos": 16 + len(DOSIS), "/usuarios": max(24, 17 + len(DOSIS))}
            limit = (180 if equipment_action else 160 if recording or path == CLAIM_ROUTE
                     else 40 if strength else 16 if work_action else limits.get(path, 4))
            form = parse_qs(self.rfile.read(int(length)).decode("utf-8"), max_num_fields=limit)
        except ValueError:
            self.send_error(400)
            return
        previous_token = self.session_token()
        accounts = self.server.accounts
        if path == MOISTURE:
            username = accounts.current_user(previous_token)
            if not username or "/concreto" not in allowed_modules(username) or not compare_digest(previous_token.encode(),form.get("sesion",[""])[0].encode()):
                self.send_error(403)
                return
            try:
                day = save_moisture(form,username)
            except ValueError as exc:
                day=form.get("fecha",[""])[0]
                if not valid_fundida_day(day):
                    self.send_error(400)
                    return
                self.send_page(400,"Humedad de agregados",moisture_page(previous_token,day,form=form,error=str(exc),username=username))
                return
            self.redirect(f"{MOISTURE}?fecha={day}&guardado=1")
            return
        if path==CLAIM_ROUTE:
            username=accounts.current_user(previous_token)
            if not can_build_concrete_report(username) or not compare_digest(previous_token.encode(),form.get("sesion",[""])[0].encode()):
                self.send_error(403)
                return
            try:
                data=claim_report(form,username)
            except ValueError as exc:
                data=str(exc).encode()
                self.send_response(400)
                self.send_header("Content-Type","text/plain; charset=utf-8")
            else:
                self.send_response(200)
                self.send_header("Content-Type","application/pdf")
                self.send_header("Content-Disposition",'attachment; filename="Reclamacion.pdf"')
            self.send_header("Cache-Control","no-store")
            self.send_header("Content-Length",str(len(data)))
            self.end_headers()
            self.wfile.write(data)
            return
        if strength:
            username = accounts.current_user(previous_token)
            submitted = form.get("sesion", [""])[0]
            if (not username or "/concreto" not in MODULE_ACCESS[role_of(username)]
                or not compare_digest(previous_token.encode(), submitted.encode())):
                self.send_error(403)
                return
            if "muestra" in form:
                key=form["muestra"][0]
                try:
                    save_site_results(form)
                except ValueError as error:
                    self.send_page(400,"Resistencias en obra",site_page(previous_token,username,key,error=str(error),form=form))
                    return
                self.redirect(SITE_STRENGTH+"?"+urlencode(dict(muestra=key,guardado="1")))
                return
            try:
                design = save_strength_record(form, username)
            except ValueError as error:
                content = strength_page(previous_token, form.get("diseno", [""])[0],
                                        form.get("id", [""])[0], error=str(error), values=form, username=username)
                self.send_page(400, "Resistencias de concreto", content)
                return
            self.redirect("/concreto/resistencias?" + urlencode({"diseno": design, "guardado": "1"}))
            return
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
            if action == "acero":
                username = accounts.current_user(previous_token)
                if not username or not compare_digest(previous_token.encode(), form.get("sesion", [""])[0].encode()):
                    self.send_error(403)
                    return
                try:
                    save_steel(form, username)
                except ValueError as error:
                    self.send_page(400, "Supervisión de Acero", steel_page(previous_token, username, error=str(error), form=form))
                    return
                self.redirect("/obra/acero?guardado=1")
                return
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
        if path == "/concreto/disenos":
            submitted = form.get("sesion", [""])[0]
            if (accounts.current_user(previous_token) != ADMIN_USERNAME
                or not compare_digest(previous_token.encode(), submitted.encode())):
                self.send_error(403)
                return
            try:
                concrete_admin_update(accounts, {**form, "accion": ["diseno"]})
            except ValueError as error:
                self.send_page(400, "Diseños de mezcla", concrete_design_page(previous_token, error=str(error), values=form))
                return
            self.redirect("/concreto/disenos?creado=1")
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
                        concrete_admin_update(accounts, form)
                    self.redirect("/usuarios?actualizado=1")
                    return
                accounts.create_operator(username, password, form.get("firma_laboratorista", [""])[0],form.get("area",[""])[0],form.get("equipo",[""])[0])
            except ValueError as error:
                self.send_page(400, "Usuarios", users_page(accounts, previous_token, error=str(error)))
                return
            self.redirect("/usuarios?creado=1")
            return
        if recording:
            username = accounts.current_user(previous_token)
            submitted = form.get("sesion", [""])[0]
            if (not username or "/concreto" not in MODULE_ACCESS[role_of(username)]
                or not compare_digest(previous_token.encode(), submitted.encode())):
                self.send_error(403)
                return
            identifier = int(modification[2]) if modification else None
            if modification and modification[1] == "eliminar":
                revision = form.get("revision", [""])[0]
                if not revision.isascii() or not revision.isdecimal() or len(revision) > 12:
                    self.send_error(400)
                    return
                with connect(SAMPLES_DB) as db:
                    db.execute("BEGIN IMMEDIATE")
                    row = db.execute("SELECT sample_date, revision FROM samples WHERE id = ? AND deleted_at IS NULL", (identifier,)).fetchone()
                    if row is None or row[1] != int(revision):
                        self.send_error(409, "Registro modificado o eliminado")
                        return
                    day = row[0]
                    confirmed = form.get("confirmar") == ["si"]
                    if confirmed:
                        db.execute(
                            "UPDATE samples SET deleted_at = ?, revision = revision + 1 "
                            "WHERE id = ? AND deleted_at IS NULL AND revision = ?",
                            (local_timestamp(), identifier, int(revision)),
                        )
                if confirmed:
                    self.redirect(f"/concreto/registros?fecha={day}&eliminado=1")
                else:
                    content = f"""
<section class="module"><h2>¿Estás seguro de eliminar este archivo?</h2>
<form method="post" action="/concreto/eliminar/{identifier}">
<input type="hidden" name="sesion" value="{escape(previous_token, quote=True)}">
<input type="hidden" name="revision" value="{revision}">
<input type="hidden" name="confirmar" value="si">
<button class="concrete-delete" type="submit">Sí, eliminar</button>
<a href="/concreto/registros?fecha={day}">Cancelar</a>
</form></section>"""
                    self.send_page(200, "Confirmar eliminación", content)
                return
            asynchronous = self.headers.get("X-Registro") == "muestra"
            try:
                save_sample(form, username, identifier)
            except (ValueError, InvalidOperation) as error:
                message = str(error) if isinstance(error, ValueError) else "Ingresa un valor válido de asentamiento."
                if asynchronous:
                    body=message.encode("utf-8")
                    self.send_response(400)
                    self.send_header("Content-Type","text/plain; charset=utf-8")
                    self.send_header("Content-Length",str(len(body)))
                    self.end_headers()
                    self.wfile.write(body)
                    return
                content = concrete_page(previous_token, values=form, error=message, username=username, identifier=identifier)
                self.send_page(400, "Concreto", content)
                return
            if asynchronous:
                self.send_response(204)
                self.send_header("X-Registro","guardado")
                self.send_header("X-Fecha-Registro",form["fecha"][0])
                self.end_headers()
                return
            self.redirect(f"/concreto/registros?fecha={form['fecha'][0].strip()}&guardado=1")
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
        target = form.get("volver_foto", [""])[0]
        if not fullmatch(PHOTO_ROUTE, target):
            target = ""
        if token is None:
            self.login_page(failed=True, photo_path=target)
            return
        user = accounts.current_user(token)
        if target and not can_build_concrete_report(user):
            target = ""
        landing = {"concreto":"/concreto","obra":"/obra","equipos":"/equipos","sst":"/sst"}.get(role_of(user),"/")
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
        edit_photo_match = fullmatch(EDIT_PHOTO_ROUTE, path)
        photo_match = fullmatch(PHOTO_ROUTE, path) or edit_photo_match
        if not username:
            if photo_match and not edit_photo_match:
                self.login_page(include_body, photo_path=path)
            elif path == "/ingresar":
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
        if path in (ALBUM_PATH,ALBUM_PATH+".zip"):
            if "/concreto" not in allowed or not can_build_concrete_report(username):
                self.send_error(403)
                return
            query=parse_qs(urlsplit(self.path).query)
            day=query.get("fecha",[""])[0]
            kind=query.get("tipo",[""])[0]
            if (day and not valid_fundida_day(day)) or (kind and (not day or kind not in (*CONCRETE_TYPES,"sin_tipo"))):
                self.send_error(400)
                return
            if path==ALBUM_PATH:
                page_raw=query.get("pagina",["1"])[0]
                if not fullmatch(r"[1-9][0-9]{0,5}",page_raw):
                    self.send_error(400,"Página inválida")
                    return
                self.send_page(200,ALBUM_ROOT,album_page(day,kind,int(page_raw)),include_body)
                return
            from tempfile import TemporaryFile
            from shutil import copyfileobj
            with TemporaryFile() as output:
                album_export(output,day,kind)
                self.send_response(200)
                self.send_header("Content-Type","application/zip")
                self.send_header("Content-Disposition",f'attachment; filename="Fundidas-{day or "todas"}-{kind or "registro"}.zip"')
                self.send_header("Content-Length",str(output.tell()))
                self.send_header("Cache-Control","private, no-store")
                self.end_headers()
                if include_body:
                    output.seek(0)
                    copyfileobj(output,self.wfile)
            return
        if photo_match:
            # The edit preview has exactly the same role access as /concreto/editar/<id>.
            # The original photo/report links retain their manager-only authorization.
            if "/concreto" not in allowed or (not edit_photo_match and not can_build_concrete_report(username)):
                self.send_error(403)
                return
            data = evidence_bytes(*photo_match.groups())
            if not data:
                self.send_error(404, "Foto no disponible o reemplazada")
                return
            etag = '"' + photo_match.group(3) + '"'
            if self.headers.get("If-None-Match") == etag:
                self.send_response(304)
                self.send_header("ETag",etag)
                self.send_header("Cache-Control","private, no-cache, must-revalidate")
                self.send_header("Vary","Cookie")
                self.end_headers()
                return
            self.send_response(200)
            self.send_header("Content-Type", "image/jpeg")
            self.send_header("Content-Disposition", "inline")
            self.send_header("ETag",etag)
            self.send_header("Vary","Cookie")
            self.send_header("Cache-Control", "private, no-cache, must-revalidate")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            if include_body:
                self.wfile.write(data)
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
                self.send_header("Content-Disposition", f'attachment; filename="{inspection_format_code(key)}-checklist-{key}-{identifier}.pdf"')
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
        elif path == "/obra/acero":
            if "/obra" not in allowed:
                self.send_error(403)
                return
            query = parse_qs(urlsplit(self.path).query)
            title, content = "Supervisión de Acero", steel_page(token, username, saved=query.get("guardado") == ["1"])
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
        elif path==CLAIM_ROUTE and "/concreto" in allowed:
            if not can_build_concrete_report(username):
                self.send_error(403)
                return
            selected=parse_qs(urlsplit(self.path).query).get("id",[""])[0]
            reference=parse_qs(urlsplit(self.path).query).get("referencia",[""])[0]
            title,content=CLAIM_TITLE,claim_page(token,selected if fullmatch("[0-9]{1,18}",selected) else "",reference)
        elif path == "/concreto/disenos" and "/concreto" in allowed:
            title = "Diseños de mezcla"
            if username == ADMIN_USERNAME:
                saved = parse_qs(urlsplit(self.path).query).get("creado") == ["1"]
                content = concrete_design_page(token, saved=saved)
            else:
                content = concrete_design_catalog()
        elif path in ("/concreto/resistencias", "/concreto/resistencias/csv", "/concreto/resistencias/pdf") and "/concreto" in allowed:
            query = parse_qs(urlsplit(self.path).query)
            design = query.get("diseno", [""])[0]
            if path.endswith("/pdf"):
                if not can_build_concrete_report(username):
                    self.send_error(403)
                    return
                selected = query.get("testigo", [""])[0]
                if "muestra" in query:
                    try:
                        report=site_report(query["muestra"][0],query.get("grupo")==["1"],username)
                    except ValueError:
                        report=None
                else:
                    report = strength_report(design, selected, username)
                if report is None:
                    self.send_error(404, "Sin registros de resistencia")
                    return
                self.send_response(200)
                self.send_header("Content-Type", "application/pdf")
                self.send_header("Content-Disposition", 'attachment; filename="informe-resistencias.pdf"')
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(report)))
                self.end_headers()
                if include_body:
                    self.wfile.write(report)
                return
            if path.endswith("/csv"):
                payload = strength_csv(design)
                self.send_response(200)
                self.send_header("Content-Type", "text/csv; charset=utf-8")
                self.send_header("Content-Disposition", 'attachment; filename="resistencias.csv"')
                self.send_header("Cache-Control", "no-store")
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                if include_body:
                    self.wfile.write(payload)
                return
            title = "Resistencias de concreto"
            if any(k in query for k in ("historico","diseno","testigo")):
                content = '<a class="back" href="/concreto/resistencias">Volver a muestras de obra</a>'+strength_page(token, design, query.get("testigo", [""])[0], saved=query.get("guardado") == ["1"], username=username)
            else:
                content=site_page(token,username,query.get("muestra",[""])[0],saved=query.get("guardado")==["1"],filters=query)
        elif (path == "/concreto/registros/asc-fo-19" or fullmatch(r"/concreto/registros/asc-fo-19/[0-9]{1,12}",path)) and "/concreto" in allowed:
            if not can_build_concrete_report(username):
                self.send_error(403)
                return
            identifier = int(path.rsplit("/",1)[1]) if path != "/concreto/registros/asc-fo-19" else None
            day = parse_qs(urlsplit(self.path).query).get("fecha", [concrete_today()])[0]
            if identifier is None and not valid_fundida_day(day):
                self.send_error(400,"Fecha invalida")
                return
            workbook = asc19_workbook(day,identifier)
            if workbook is None:
                self.send_error(404)
                return
            suffix = str(identifier) if identifier is not None else day
            self.send_response(200)
            self.send_header("Content-Type","application/vnd.openxmlformats-officedocument.spreadsheetml.sheet")
            self.send_header("Content-Disposition",f'attachment; filename="Registro-asentamientos-{suffix}.xlsx"')
            self.send_header("Cache-Control","private, no-store")
            self.send_header("Content-Length",str(len(workbook)))
            self.end_headers()
            if include_body:
                self.wfile.write(workbook)
            return
        elif path == "/concreto/registros/asc-fo-07" and "/concreto" in allowed:
            if not can_build_concrete_report(username):
                self.send_error(403)
                return
            day = parse_qs(urlsplit(self.path).query).get("fecha", [concrete_today()])[0]
            if not valid_fundida_day(day):
                self.send_error(400, "Fecha invalida")
                return
            workbook = asc_samples_workbook(day)
            self.send_response(200)
            self.send_header("Content-Type", "application/vnd.openxmlformats-officedocument.spreadsheetml.sheet")
            self.send_header("Content-Disposition", f'attachment; filename="{"Registro-muestras"}-{day}.xlsx"')
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(workbook)))
            self.end_headers()
            if include_body:
                self.wfile.write(workbook)
            return
        elif path == "/concreto" and "/concreto" in allowed and not (
            {"fecha", "guardado", "eliminado"} & parse_qs(urlsplit(self.path).query).keys()
        ):
            title, content = "Concreto", concrete_hub(username)
        elif path == MOISTURE and "/concreto" in allowed:
            query=parse_qs(urlsplit(self.path).query)
            day=query.get("fecha",[concrete_today()])[0]
            if not valid_fundida_day(day):
                self.send_error(400)
                return
            if query.get("pdf")==["1"]:
                payload=moisture_pdf(day)
                self.send_response(200)
                self.send_header("Content-Type","application/pdf")
                self.send_header("Content-Disposition",f'inline; filename="{"Registro-humedad"}-{day}.pdf"')
                self.send_header("Cache-Control","private, no-store")
                self.send_header("Content-Length",str(len(payload)))
                self.end_headers()
                if include_body:self.wfile.write(payload)
                return
            title,content="Humedad de agregados",moisture_page(token,day,query.get("guardado")==["1"],username=username)
        elif path in (DAILY_PATH, DAILY_PDF, DAILY_PDF+"/pdf") and "/concreto" in allowed:
            manager = can_build_concrete_report(username)
            if path != DAILY_PATH and not manager:
                self.send_error(403)
                return
            query = parse_qs(urlsplit(self.path).query)
            if path == DAILY_PDF+"/pdf":
                day = query.get("fecha",[""])[0]
                if not valid_fundida_day(day):
                    self.send_error(400)
                    return
                with connect(SAMPLES_DB) as db:
                    row = db.execute("SELECT pdf FROM daily_reports WHERE day=? AND issued IS NOT NULL",(day,)).fetchone()
                if not row:
                    self.send_error(404)
                    return
                self.send_response(200)
                self.send_header("Content-Type","application/pdf")
                # Reports are not part of the master form numbering.
                self.send_header("Content-Disposition",f'attachment; filename="fundida-{day}.pdf"')
                self.send_header("Cache-Control","private, no-store")
                self.send_header("Content-Length",str(len(row[0])))
                self.end_headers()
                if include_body:
                    self.wfile.write(row[0])
                return
            month = query.get("mes",[concrete_today()[:7] if path==DAILY_PDF else ""])[0]
            if month and (not valid_fundida_day(month+"-01") or month in ("0001-01","9999-12")):
                self.send_error(400)
                return
            title = "Informes generales" if path==DAILY_PDF else "Asentamientos"
            content = daily_folders(month,path==DAILY_PDF,manager)
        elif path in ("/concreto", "/concreto/registros", "/concreto/registrar", "/concreto/fundida/pdf") and "/concreto" in allowed:
            query = parse_qs(urlsplit(self.path).query)
            day = query.get("fecha", [concrete_today()])[0]
            if not valid_fundida_day(day):
                self.send_error(400, "Fecha invalida")
                return
            if path == "/concreto/fundida/pdf":
                if not can_build_concrete_report(username):
                    self.send_error(403)
                    return
                host, port = self.server.server_address
                origin = PUBLIC_ORIGIN or f"http://{host}:{port}"
                with connect(SAMPLES_DB) as db:
                    version = daily_revision(db,day)
                report = fundida_report(day, username, origin)
                if report and include_body and query.get("solo_descarga") != ["1"]:
                    with connect(SAMPLES_DB) as db:
                        db.execute("BEGIN IMMEDIATE")
                        if version != daily_revision(db,day):
                            self.send_error(409,"Los registros cambiaron. Genera de nuevo el informe.")
                            return
                        # Preserve previously issued reports byte-for-byte. New downloads
                        # are rendered from the current records, but never replace an archive.
                        db.execute("""INSERT INTO daily_reports(day,revision,issued,pdf) VALUES(?,?,?,?)
                                      ON CONFLICT(day) DO UPDATE SET revision=excluded.revision,
                                          issued=excluded.issued,pdf=excluded.pdf
                                      WHERE daily_reports.issued IS NULL OR daily_reports.pdf IS NULL OR length(daily_reports.pdf)=0""",
                                   (day,version,local_timestamp(),report))
                if report is None:
                    title = "Informe diario de fundida"
                    content = f'<p>No hay registros para {day}.</p><a href="/concreto/registros?fecha={day}">Volver al historial</a>'
                    status = 404
                else:
                    self.send_response(200)
                    self.send_header("Content-Type", "application/pdf")
                    self.send_header("Content-Disposition", f'attachment; filename="fundida-{day}.pdf"')
                    self.send_header("Cache-Control", "no-store")
                    self.send_header("Content-Length", str(len(report)))
                    self.end_headers()
                    if include_body:
                        self.wfile.write(report)
                    return
            elif path == "/concreto/registrar":
                title, content = "Concreto", concrete_page(token, day=day, username=username)
            else:
                title = "Registros de asentamientos y muestras"
                content = (concrete_history(day, query.get("guardado") == ["1"], token, username,
                            query.get("eliminado") == ["1"]) if "fecha" in query else registration_start(day))
        elif path.startswith("/concreto/editar/") and "/concreto" in allowed:
            match = fullmatch(r"/concreto/editar/([0-9]{1,18})", path)
            values = load_concrete_edit(int(match[1])) if match else None
            if values is None:
                self.send_error(404)
                return
            title, content = "Concreto", concrete_page(token, day=values["fecha"][0], values=values, username=username, identifier=int(match[1]))
        elif path.startswith("/concreto/informe/") and "/concreto" in allowed:
            if not can_build_concrete_report(username):
                self.send_error(403)
                return
            key = path.rsplit("/", 1)[-1]
            report = sample_report(int(key), username) if key.isascii() and key.isdecimal() and len(key) <= 18 else None
            if report is None:
                status, title = 404, "Informe no encontrado"
                content = '<a href="/concreto">Volver a Concreto</a>'
            else:
                title, content = "Informe de asentamiento", report
        elif path in ("/", EQUIPMENT_HUB):
            inside = path == EQUIPMENT_HUB
            cards = "".join(
                f'<a class="card interactive-card" href="{route}" data-module="{route[1:]}">'
                f'<span class="card-art">{module_art(route[1:])}</span>'
                f'<span class="card-copy"><strong>{name}</strong><span>{MODULE_DESCRIPTIONS[route]}</span></span>'
                f'<span class="card-action">Abrir {name}</span></a>'
                for route, (name, _) in MODULES.items()
                if route in allowed and route != "/obra/acero" and (route in EQUIPMENT_SECTIONS) == inside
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
    port = int(environ.get("PORT", "8000"))
    host = "0.0.0.0" if hosted else "127.0.0.1"
    password = environ.get("OBRA_ADMIN_PASSWORD")
    if not 12 <= len(password or "") <= 128:
        raise SystemExit("Configura OBRA_ADMIN_PASSWORD con una contraseña de 12 a 128 caracteres.")
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    with ThreadingHTTPServer((host, port), AppHandler) as server:
        server.accounts = Accounts(admin_password=password)
        init_samples()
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
