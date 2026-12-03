#!/usr/bin/env python3
"""Strictly check SDP optimizer interface, oracle, repair and analysis components, without claiming mission completion."""
from pathlib import Path
import argparse
import re
import subprocess
import sys

args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--skip-build',action='store_true')
opt=args.parse_args()
root=Path(__file__).resolve().parents[1]
mission=root/'prove2me'/'mission_goal'

def run(command):
    p=subprocess.run(command,cwd=mission,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout,end='')
    if p.returncode:
        sys.exit(p.returncode)
    return p.stdout

if not opt.skip_build:
    run(['lake','build','Theorems.Lemmas.SdpZwickBridge',
         'Theorems.Lemmas.SdpEncodingBounds','Theorems.Lemmas.BHPZDefs',
         'Theorems.Lemmas.SdpOracleIntegration','Theorems.Lemmas.SdpOptimizationBudget'])
allowed={'propext','Classical.choice','Quot.sound'}
count=0
for filename,expected in [('Check_SdpRepair.lean',4),('Check_SdpIntegration.lean',10),
                          ('Check_ZwickAnalytic.lean',15),('Check_SdpOracle.lean',14),('Check_MissionSdp.lean',25),
                          ('Check_SdpBalls.lean',7),('Check_SdpLevelBox.lean',4),
                          ('Check_EllipsoidStep.lean',3),('Check_EllipsoidVolume.lean',4),
                          ('Check_EllipsoidMethod.lean',6),('Check_EllipsoidCount.lean',4),
                          ('Check_EllipsoidBox.lean',5),('Check_EllipsoidBridge.lean',6),
                          ('Check_EllipsoidSdp.lean',4),('Check_EllipsoidInexact.lean',2)]:
    output=run(['lake','env','lean','Checks/'+filename])
    reports=re.findall(r'depends on axioms:\s*\[([^]]*)\]',output)
    none=len(re.findall(r'does not depend on any axioms',output))
    if len(reports)+none!=expected:
        sys.exit('Unexpected dependency report count for '+filename)
    for report in reports:
        extra={name.strip() for name in report.split(',') if name.strip()}-allowed
        if extra:
            sys.exit('Unapproved axioms: '+', '.join(sorted(extra)))
    count+=expected
print(f'PASS: {count} selected declarations checked with standard logical axioms only.')
run(['lake','env','lean','--run','Checks/Test_RationalPsd.lean'])
run(['lake','env','lean','--run','Checks/Test_WeakFeasibility.lean'])
run(['lake','env','lean','--run','Checks/Test_MissionSdp.lean'])
print('PASS: 39 exact rational runtime tests.')
print('The numerical SDP optimizer and deterministic rounding machine remain unproved.')
