#!/usr/bin/env python3
"""Audit the certificate-based intermediate rounding component only.
Does not assert automatic certificates, global precision, or TM2 completion.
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
    p = subprocess.run(command, cwd=mission, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end='', flush=True)
    if p.returncode:
        raise SystemExit(p.returncode)
    return p.stdout

for name in ['EllipsoidRoundBounds', 'EllipsoidRoundGeometry', 'EllipsoidStateRounding']:
    text = (mission/'Theorems'/'Lemmas'/(name+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b', text, re.M):
        raise SystemExit('Forbidden admission or oracle in '+name)

if not args.skip_build:
    run(['lake', 'build', 'Theorems.Lemmas.EllipsoidStateRounding'])
output = run(['lake', 'env', 'lean', 'Checks/Check_IntermediateRounding.lean'])
reports = re.findall(r'depends on axioms:\s*\[([^]]*)\]', output)
no_axioms = len(re.findall(r'does not depend on any axioms', output))
if len(reports)+no_axioms != 25:
    raise SystemExit('Expected exactly 25 dependency reports')
for report in reports:
    extra = {x.strip() for x in report.split(',') if x.strip()}-{'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit('Unapproved axioms: '+', '.join(sorted(extra)))
output = run(['lake', 'env', 'lean', '--run', 'Checks/Test_IntermediateRounding.lean'])
if len(re.findall(r'^PASS:', output, re.M)) != 12:
    raise SystemExit('Expected 11 runtime case reports and one summary')
print('PASS: 25 declarations and 11 exact rational runtime cases.')
print('This scoped run does not audit automatic inverses; use check_auto_rounding.py for that component. Uniform iteration bit bounds and the full solver remain open.')
