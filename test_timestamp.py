import os,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
import app

class TimestampTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory()
        self.db=Path(self.tmp.name)/'samples.sqlite3'
        self.patches=[patch.object(app,'SAMPLES_DB',self.db),patch.object(app,'assignment',lambda user:'Laboratorista'),patch.object(app,'can_build_concrete_report',lambda user:user=='admin'),patch.object(app,'local_timestamp',lambda:'2026-12-31 09:17:43')]
        for p in self.patches:p.start()
        app.init_samples()
    def tearDown(self):
        for p in reversed(self.patches):p.stop()
        self.tmp.cleanup()
    def payload(self):
        return {k:[v] for k,v in dict(fecha='2026-12-30',hora='14:00',elemento='Viga',asentamiento='5',hacer_muestra='no').items()}
    def saved(self,identifier):
        with app.connect(self.db) as db:return db.execute('SELECT sample_date,sample_time FROM samples WHERE id=?',(identifier,)).fetchone()
    def test_admin_accepts_browser_minutes(self):
        identifier=app.save_sample(self.payload(),'admin')
        self.assertEqual(self.saved(identifier),('2026-12-30','14:00:00'))
    def test_non_admin_ignores_submitted_timestamp(self):
        identifier=app.save_sample(self.payload(),'operario')
        self.assertEqual(self.saved(identifier),('2026-12-31','09:17:43'))
    def test_admin_edit(self):
        identifier=app.save_sample(self.payload(),'admin')
        payload=self.payload();payload.update(fecha=['2026-12-28'],hora=['23:59:59'],revision=['0'])
        app.save_sample(payload,'admin',identifier)
        self.assertEqual(self.saved(identifier),('2026-12-28','23:59:59'))
    def test_admin_rejects_invalid(self):
        for day,hour in [('2026-02-30','14:00'),('2026-12-30','25:00'),('2026-12-3','10:00')]:
            with self.assertRaises(ValueError):app.admin_sample_timestamp(day,hour)
    def test_nonadmin_preserves_original_on_edit(self):
        identifier=app.save_sample(self.payload(),'admin')
        payload=self.payload();payload.update(fecha=['2026-12-28'],hora=['23:59:59'],revision=['0'])
        app.save_sample(payload,'operario',identifier)
        self.assertEqual(self.saved(identifier),('2026-12-30','14:00:00'))

if __name__=='__main__':unittest.main()
