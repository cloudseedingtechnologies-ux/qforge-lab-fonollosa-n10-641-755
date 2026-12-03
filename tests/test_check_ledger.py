import csv, os, shutil, subprocess, sys, tempfile, unittest
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def run(csvp, logs): return subprocess.run([sys.executable, '-B', os.path.join(ROOT, 'tools/check_ledger.py'), csvp, logs], capture_output=True, text=True).returncode
class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp(); self.logs = os.path.join(self.d, 'logs'); shutil.copytree(os.path.join(ROOT, 'data/engine_logs'), self.logs)
        self.rows = list(csv.DictReader(open(os.path.join(ROOT, 'data/fon10_641_700.csv')))); self.c = os.path.join(self.d, 'l.csv')
    def write(self):
        w = csv.DictWriter(open(self.c, 'w', newline=''), fieldnames=list(self.rows[0])); w.writeheader(); w.writerows(self.rows)
    def tearDown(self): shutil.rmtree(self.d, ignore_errors=True)
    def test_good(self): self.write(); self.assertEqual(run(self.c, self.logs), 0)
    def test_gap(self): del self.rows[7]; self.write(); self.assertNotEqual(run(self.c, self.logs), 0)
    def test_hit(self): self.rows[3]['status'] = 'FOUND'; self.write(); self.assertNotEqual(run(self.c, self.logs), 0)
    def test_nodes(self): self.rows[5]['total_nodes'] = str(int(self.rows[5]['total_nodes']) + 1); self.write(); self.assertNotEqual(run(self.c, self.logs), 0)
    def test_log_tamper(self):
        self.write(); p = os.path.join(self.logs, 'fon10_N650.log'); s = open(p).read().replace('total_hits=0', 'total_hits=1'); open(p, 'w').write(s); self.assertNotEqual(run(self.c, self.logs), 0)
if __name__ == '__main__': unittest.main()
