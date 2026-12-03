#!/usr/bin/env python3
"""Verify the new components only. Success does not certify the mission."""
from pathlib import Path
import json
import re
import subprocess
import sys

root=Path(__file__).resolve().parents[1]
mission=root/'prove2me'/'mission_goal'
def run(cmd,cwd):
    p=subprocess.run(cmd,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout,end='')
    if p.returncode:
        sys.exit(p.returncode)
    return p.stdout
run(['lake','build','Theorems.Lemmas.ZwickAnalyticBound'],mission)
audit=run(['lake','env','lean','Checks/Check_ZwickAnalytic.lean'],mission)
reports=re.findall(r'depends on axioms:\s*\[([^]]*)\]',audit)
if len(reports)!=15:
    sys.exit('Expected fifteen kernel dependency reports; inspect output.')
allowed={'propext','Classical.choice','Quot.sound'}
for report in reports:
    extra={name.strip() for name in report.split(',') if name.strip()}-allowed
    if extra:
        sys.exit('Unexpected axioms: '+', '.join(sorted(extra)))
run([sys.executable,'zwick/verify_analytic_bound.py'],root)
run([sys.executable,'-m','unittest','discover','-s','zwick','-p','test_*.py','-v'],root)
print('PASS: fifteen Lean support theorems; external interval check; five tests. Mission remains incomplete.')
