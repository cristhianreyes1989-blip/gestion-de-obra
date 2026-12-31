import os
import tempfile
import unittest
from pathlib import Path

from start_railway import configure


class StartupTests(unittest.TestCase):
    def test_missing_volume_fails(self):
        with self.assertRaises(RuntimeError):
            configure({}, set())

    def test_existing_directory_without_mount_fails(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaises(RuntimeError):
                configure({"RAILWAY_VOLUME_MOUNT_PATH": d}, set())

    def test_configured_volume_uses_durable_path(self):
        with tempfile.TemporaryDirectory() as d:
            env = {"RAILWAY_VOLUME_MOUNT_PATH": d,
                   "RAILWAY_PUBLIC_DOMAIN": "test.up.railway.app",
                   "PORT": "9000",
                   "OBRA_ADMIN_PASSWORD": "test-only-secret"}
            configure(env, {Path(d).resolve()})
            self.assertEqual(env["OBRA_DATA_DIR"], str(Path(d).resolve()))
            self.assertEqual(env["PUBLIC_ORIGIN"], "https://test.up.railway.app")
            self.assertEqual(env["PORT"], "9000")


if __name__ == "__main__":
    unittest.main()
