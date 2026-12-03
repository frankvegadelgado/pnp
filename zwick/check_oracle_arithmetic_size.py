#!/usr/bin/env python3
"""Strict local oracle arithmetic, determinant and inverse-output size audit.
This is not a proof of recursive elimination or Gauss-Jordan work sizes.
"""
from pathlib import Path
import argparse
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--skip-build', action='store_true')
args = parser.parse_args()
mission = Path(__file__).resolve().parents[1]/'prove2me'/'mission_goal'
modules = ['SdpOracleArithmeticSize', 'RationalDeterminantSize', 'RationalInverseSize']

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

for name in modules:
    source = (mission/'Theorems'/'Lemmas'/(name+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b', source, re.M):
        raise SystemExit('Forbidden admission or oracle in '+name)
for name in ['Check_OracleArithmeticSize', 'Test_OracleArithmeticSize']:
    source = (mission/'Checks'/(name+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b', source, re.M):
        raise SystemExit('Forbidden admission or oracle in '+name)
if not args.skip_build:
    run(['lake', 'build']+['Theorems.Lemmas.'+m for m in modules])
output = run(['lake', 'env', 'lean', 'Checks/Check_OracleArithmeticSize.lean'])
reports = re.findall(r'depends on axioms:\s*\[([^]]*)\]', output)
no_axioms = len(re.findall(r'does not depend on any axioms', output))
if len(reports)+no_axioms != 33:
    raise SystemExit('Expected exactly 33 dependency reports')
for report in reports:
    extra = {x.strip() for x in report.split(',') if x.strip()}-{'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit('Unapproved axioms: '+', '.join(sorted(extra)))
output = run(['lake', 'env', 'lean', '--run', 'Checks/Test_OracleArithmeticSize.lean'])
if len(re.findall(r'^PASS:', output, re.M)) != 23:
    raise SystemExit('Expected 22 runtime group reports and one summary')
print('PASS: 33 declarations and 22 exact rational runtime groups.')
print('Local oracle arithmetic, determinants and inverse outputs bounded; full elimination/TM2 remain open.')
