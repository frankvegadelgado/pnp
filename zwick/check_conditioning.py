#!/usr/bin/env python3
"""Audit cut-independent inverse growth and uniform grid binary width.
Does not assert bounds for every rational intermediate or a TM2 construction.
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

for name in ['RationalProjector', 'EllipsoidConditioning', 'EllipsoidInverseGrowth', 'EllipsoidPrecisionBits']:
    text = (mission/'Theorems'/'Lemmas'/(name+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b', text, re.M):
        raise SystemExit('Forbidden admission or oracle in '+name)

if not args.skip_build:
    run(['lake', 'build', 'Theorems.Lemmas.EllipsoidPrecisionBits'])
output = run(['lake', 'env', 'lean', 'Checks/Check_Conditioning.lean'])
reports = re.findall(r'depends on axioms:\s*\[([^]]*)\]', output)
no_axioms = len(re.findall(r'does not depend on any axioms', output))
if len(reports)+no_axioms != 32:
    raise SystemExit('Expected exactly 32 dependency reports')
for report in reports:
    extra = {x.strip() for x in report.split(',') if x.strip()}-{'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit('Unapproved axioms: '+', '.join(sorted(extra)))
output = run(['lake', 'env', 'lean', '--run', 'Checks/Test_Conditioning.lean'])
if len(re.findall(r'^PASS:', output, re.M)) != 14:
    raise SystemExit('Expected 13 runtime group reports and one summary')
print('PASS: 32 declarations and 13 exact rational runtime groups, including 16 bounded adaptive cuts.')
print('Inverse growth and grid bit width are bounded; full intermediate arithmetic bounds and TM2 proofs remain open.')
