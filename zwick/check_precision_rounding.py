#!/usr/bin/env python3
"""Audit guaranteed per-state precision and the adaptive rounding interface.
Does not assert uniform iteration bit bounds or TM2 completion.
"""
from pathlib import Path
import argparse
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--skip-build', action='store_true')
args = parser.parse_args()
mission = Path(__file__).resolve().parents[1]/'prove2me'/'mission_goal'

def run(command):
    p = subprocess.Popen(command, cwd=mission, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = []
    for line in p.stdout:
        print(line, end='', flush=True)
        lines.append(line)
    code = p.wait()
    if code:
        raise SystemExit(code)
    return ''.join(lines)

for name in ['RationalMatrixMass', 'EllipsoidPrecision']:
    text = (mission/'Theorems'/'Lemmas'/(name+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b', text, re.M):
        raise SystemExit('Forbidden admission or oracle in '+name)

if not args.skip_build:
    run(['lake', 'build', 'Theorems.Lemmas.EllipsoidPrecision'])
output = run(['lake', 'env', 'lean', 'Checks/Check_PrecisionRounding.lean'])
reports = re.findall(r'depends on axioms:\s*\[([^]]*)\]', output)
no_axioms = len(re.findall(r'does not depend on any axioms', output))
if len(reports)+no_axioms != 31:
    raise SystemExit('Expected exactly 31 dependency reports')
for report in reports:
    extra = {x.strip() for x in report.split(',') if x.strip()}-{'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit('Unapproved axioms: '+', '.join(sorted(extra)))
output = run(['lake', 'env', 'lean', '--run', 'Checks/Test_PrecisionRounding.lean'])
if len(re.findall(r'^PASS:', output, re.M)) != 15:
    raise SystemExit('Expected 14 runtime group reports and one summary')
print('PASS: 31 declarations and 14 exact rational runtime groups, including 16 adaptive rounded cuts.')
print('Per-state acceptance is proved. See check_conditioning.py and check_stored_encoding.py for trace bounds; full temporary arithmetic and TM2 proofs remain open.')
