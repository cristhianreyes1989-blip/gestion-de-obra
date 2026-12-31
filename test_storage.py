import os
import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import libsql
import app
import obra_storage


class ExternalStorageTests(unittest.TestCase):
    def test_driver_schema_transactions_and_retention(self):
        # Use libSQL locally for a deterministic DB-API compatibility test.
        # The same adapter receives a remote libSQL connection in production.
        # No cloud credentials or real project data are used by this test.
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)

            def factory(database):
                return obra_storage._RemoteConnection(libsql.connect(str(root / Path(database).name)))

            with patch.object(app, 'connect', factory):
                app.Accounts(database=root/'usuarios.sqlite3', admin_password='Test-only-password-123')
                app.init_samples()
                app.init_equipment()
                app.init_work()
                app.steel_init()
                data = {k: [v] for k, v in dict(fecha='2026-12-30', hora='14:00',
                            elemento='Viga', asentamiento='5', hacer_muestra='no').items()}
                with patch.object(app,'assignment',lambda user:'Laboratorista'):
                    identifier = app.save_sample(data,'admin')
                photo = 'data:image/jpeg;base64,'+'A'*120000
                with factory(app.SAMPLES_DB) as db:
                    db.execute('UPDATE samples SET photo=? WHERE id=?',(photo,identifier))
                with factory(app.SAMPLES_DB) as db:
                    db.row_factory=sqlite3.Row
                    row=db.execute('SELECT sample_date,sample_time,photo FROM samples WHERE id=?',
                                   (identifier,)).fetchone()
                    self.assertEqual(row['sample_date'],'2026-12-30')
                    self.assertEqual(row[1],'14:00:00')
                    self.assertEqual(row['photo'],photo)
                self.assertEqual(app.work_data(), ([],[],[]))
                with self.assertRaises(sqlite3.IntegrityError):
                    with factory(app.SAMPLES_DB) as db:
                        db.execute('BEGIN IMMEDIATE')
                        db.execute('INSERT INTO concrete_designs(name) VALUES(?)',('temp',))
                        db.execute('INSERT INTO concrete_designs(name) VALUES(?)',('temp',))
                with factory(app.SAMPLES_DB) as db:
                    self.assertEqual(db.execute('SELECT count(*) FROM concrete_designs').fetchone()[0],0)
                self.assertEqual(len(list(root.glob('*.sqlite3'))),5)

    @patch.dict(os.environ, {'OBRA_STORAGE_MODE':'turso'}, clear=True)
    def test_missing_remote_configuration_fails_without_local_fallback(self):
        with tempfile.TemporaryDirectory() as folder:
            target=Path(folder)/'usuarios.sqlite3'
            with self.assertRaises(RuntimeError):
                obra_storage.connect(target)
            self.assertFalse(target.exists())

    @patch.dict(os.environ, {'OBRA_STORAGE_MODE':'local','RENDER':'true'}, clear=True)
    def test_no_ephemeral_storage_on_render(self):
        with self.assertRaises(RuntimeError):
            obra_storage.validate_configuration()

if __name__=='__main__':
    unittest.main()
