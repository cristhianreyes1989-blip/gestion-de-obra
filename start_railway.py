"""Railway entry point: refuse to start the app without durable storage."""
import os
import re
from pathlib import Path
from urllib.parse import urlsplit


def mounted_paths():
    # Linux records bind mounts as well as ordinary mounts here.
    try:
        lines = Path("/proc/self/mountinfo").read_text().splitlines()
    except OSError:
        return set()
    return {
        Path(re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), line.split()[4])).resolve()
        for line in lines if len(line.split()) >= 6
    }


def configure(env, mounts):
    raw = env.get("RAILWAY_VOLUME_MOUNT_PATH", "")
    if not raw or not Path(raw).is_absolute():
        raise RuntimeError("Conecta un volumen persistente a este servicio de Railway (por ejemplo, /data).")
    path = Path(raw).resolve()
    if path == Path("/") or path not in mounts or not path.is_dir():
        raise RuntimeError("El volumen persistente de Railway no está montado; se evita iniciar con datos temporales.")
    if not os.access(path, os.W_OK | os.X_OK):
        raise RuntimeError("El volumen persistente no tiene permisos de escritura.")
    env["OBRA_DATA_DIR"] = str(path)
    origin = env.get("PUBLIC_ORIGIN") or ("https://" + env.get("RAILWAY_PUBLIC_DOMAIN", ""))
    parsed = urlsplit(origin)
    if parsed.scheme != "https" or not parsed.hostname or parsed.username or parsed.password or parsed.query or parsed.fragment or parsed.path not in ("", "/"):
        raise RuntimeError("Genera un dominio HTTPS público en Railway antes de iniciar.")
    env["PUBLIC_ORIGIN"] = origin.rstrip("/")
    env.setdefault("PORT", "8080")
    if not 12 <= len(env.get("OBRA_ADMIN_PASSWORD", "")) <= 128:
        raise RuntimeError("Configura OBRA_ADMIN_PASSWORD como variable privada de Railway (12 a 128 caracteres).")


if __name__ == "__main__":
    configure(os.environ, mounted_paths())
    import app
    app.main()
