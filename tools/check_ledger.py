#!/usr/bin/env python3
"""Consistency check of data/fon10_641_755.csv against data/engine_logs/*.log (run from repo root; ledger path overridable by argv[1]).
Checks: N = 641..755 contiguous, all EMPTY with 0 hits and no overflow, log sha256 matches, and the log's own one-line summary
(total_nodes, gpu_nodes, hits, status) equals the ledger row. Exit 0 only if everything holds. Checks consistency, NOT engine correctness."""
import csv, hashlib, re, sys
path = sys.argv[1] if len(sys.argv) > 1 else 'data/fon10_641_755.csv'
logdir = sys.argv[2] if len(sys.argv) > 2 else 'data/engine_logs'
rows = list(csv.DictReader(open(path)))
ok = [int(r['N']) for r in rows] == list(range(641, 756))
pat = re.compile(r'n=(\d+) N=(\d+) status=(\w+) total_hits=(\d+) total_nodes=(\d+) gpu_nodes=(\d+) .*overflow=(\w+)')
tot = 0
for r in rows:
    N = int(r['N']); raw = open('%s/fon10_N%d.log' % (logdir, N), 'rb').read(); m = pat.search(raw.decode())
    good = (m is not None and hashlib.sha256(raw).hexdigest() == r['log_sha256'] and int(m.group(1)) == 10 and int(m.group(2)) == N
            and m.group(3) == 'EMPTY' == r['status'] and int(m.group(4)) == 0 == int(r['total_hits']) and int(m.group(5)) == int(r['total_nodes'])
            and int(m.group(6)) == int(r['gpu_nodes']) and m.group(7) == 'False' == r['overflow_flag'])
    if not good: print('BAD', N); ok = False
    tot += int(r['total_nodes'])
print('rows', len(rows), 'total_nodes', tot, 'OK' if ok else 'FAIL'); sys.exit(0 if ok else 1)
