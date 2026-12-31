"""Database routing for Gestión de Obra.

Keep SQLite for a local installation; use Turso/libSQL for hosted data.
A configured remote database must connect successfully. Never fall back to
an empty local database when the remote store is unavailable.
"""
import os
import sqlite3
from pathlib import Path
from urllib.parse import urlsplit

DATABASE_KEYS = {
    "usuarios.sqlite3": "USUARIOS",
    "asentamientos.sqlite3": "CONCRETO",
    "equipos.sqlite3": "EQUIPOS",
    "obra.sqlite3": "OBRA",
    "acero.sqlite3": "ACERO",
}


def _config():
    return os.environ.get("OBRA_STORAGE_MODE", "local").lower().strip()


def validate_configuration():
    mode = _config()
    if mode not in ("local", "turso"):
        raise RuntimeError("OBRA_STORAGE_MODE debe ser local o turso.")
    if mode == "local":
        if os.environ.get("RENDER") and not os.environ.get("OBRA_DATA_DIR"):
            raise RuntimeError("Configura almacenamiento persistente antes de iniciar en Render.")
        return
    # Check every database before opening any connection, with no credential output.
    urls = []
    for key in DATABASE_KEYS.values():
        url, _ = _credentials(key)
        urls.append(url)
    if len(set(urls)) != len(urls):
        raise RuntimeError("Configura cinco bases independientes, una por módulo.")
    try:
        import libsql  # noqa: F401
    except ImportError:
        raise RuntimeError("Instala libsql para usar el almacenamiento externo.") from None


def _credentials(key):
    url = os.environ.get(f"OBRA_TURSO_{key}_URL", "").strip()
    token = os.environ.get(f"OBRA_TURSO_{key}_TOKEN", "").strip()
    parsed = urlsplit(url)
    if (parsed.scheme not in ("libsql", "https") or not parsed.hostname or
            not parsed.hostname.endswith(".turso.io") or parsed.username or
            parsed.password or parsed.query or parsed.fragment or not token):
        raise RuntimeError(f"Falta configurar la base externa del módulo {key}.")
    return url, token


class _NamedRow(tuple):
    """sqlite3.Row-compatible indexed and named access for app queries."""
    def __new__(cls, values, names):
        row = tuple.__new__(cls, values)
        row._keys = tuple(names)
        row._indices = {name.lower(): i for i, name in reversed(list(enumerate(names)))}
        return row

    def __getitem__(self, index):
        if isinstance(index, str):
            try:
                index = self._indices[index.lower()]
            except KeyError:
                raise IndexError("No item with that key") from None
        return tuple.__getitem__(self, index)

    def keys(self):
        return list(self._keys)


class _RemoteCursor:
    def __init__(self, cursor, named=False):
        self._cursor = cursor
        self._names = tuple(col[0] for col in (cursor.description or ())) if named else None

    def _row(self, row):
        if row is None or self._names is None:
            return row
        return _NamedRow(row, self._names)

    @property
    def lastrowid(self):
        return self._cursor.lastrowid

    @property
    def rowcount(self):
        return self._cursor.rowcount

    def fetchone(self):
        return self._row(self._cursor.fetchone())

    def fetchall(self):
        return [self._row(row) for row in self._cursor.fetchall()]

    def __iter__(self):
        while True:
            row = self.fetchone()
            if row is None:
                return
            yield row


def _raise_database_error(error):
    # libsql maps constraints to ValueError rather than sqlite3.IntegrityError.
    if "constraint failed" in str(error).lower() or "sqlite_constraint" in str(error).lower():
        raise sqlite3.IntegrityError("Restricción de base de datos.") from None
    # Do not expose connection URLs, credentials, queries or remote stack traces.
    raise sqlite3.OperationalError("No se confirmó la operación en el almacenamiento externo.") from None


class _RemoteConnection:
    def __init__(self, connection):
        self._connection = connection
        self.row_factory = None

    def __enter__(self):
        return self

    def __exit__(self, kind, value, traceback):
        try:
            if kind is None:
                try:
                    self._connection.commit()
                except Exception as error:
                    _raise_database_error(error)
            else:
                try:
                    self._connection.rollback()
                except Exception:
                    # Preserve the original error, not a secondary rollback error.
                    pass
        finally:
            try:
                self._connection.close()
            except Exception:
                pass
        return False

    def execute(self, sql, parameters=()):
        try:
            return _RemoteCursor(self._connection.execute(sql, parameters), self.row_factory is sqlite3.Row)
        except Exception as error:
            _raise_database_error(error)

    def executescript(self, sql):
        # Current app scripts contain only schema statements. Execute each complete
        # SQL statement through the driver, including semicolons in quoted strings.
        statement = ""
        for character in sql:
            statement += character
            if character == ";" and sqlite3.complete_statement(statement):
                self.execute(statement)
                statement = ""
        if statement.strip():
            self.execute(statement)


def connect(database):
    if _config() != "turso":
        return sqlite3.connect(database)
    key = DATABASE_KEYS.get(Path(database).name)
    if key is None:
        raise RuntimeError("Base de datos no registrada para almacenamiento externo.")
    url, token = _credentials(key)
    try:
        import libsql
        return _RemoteConnection(libsql.connect(database=url, auth_token=token))
    except Exception as error:
        _raise_database_error(error)
