#!/usr/bin/env python3
"""Exact interval check of Zwick's local inequality, not a Lean kernel proof.

Checks c=979/1000, rho=4543/5000 on [-1,1]^3 with a+b+d >= -1.
See README.md for the calculus reduction justifying scalar minima and coverage.
All arithmetic used for acceptance is integer/rational, with outward rounding.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import argparse
import json
import time

ARGS = argparse.ArgumentParser(description=__doc__)
ARGS.add_argument("--rho", default="4543/5000")
ARGS.add_argument("--max-boxes", type=int, default=200000)
OPTIONS = ARGS.parse_args() if __name__ == "__main__" else ARGS.parse_args([])
RHO_Q = Q(OPTIONS.rho)
if not __debug__:
    raise RuntimeError("Run without -O: verification assertions must remain enabled")
S = 10**35

def scalar(q):
    q = Q(q)
    return (q.numerator*S//q.denominator, -((-q.numerator*S)//q.denominator))

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[1],-a[0])
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    p=[x*y for x in a for y in b]
    return (min(p)//S, -(-max(p)//S))
def div(a,b):
    assert b[0]>0
    v=[Q(x*S,y) for x in a for y in b]
    lo,hi=min(v),max(v)
    return (lo.numerator//lo.denominator,-(-hi.numerator//hi.denominator))
def sqrt(a):
    assert a[0]>=0
    lo=isqrt(a[0]*S); hi=isqrt(a[1]*S)
    return (lo, hi+(hi*hi<a[1]*S))

ZERO=scalar(0); ONE=scalar(1)
C=scalar(Q(979,1000)); RHO=scalar(RHO_Q)

def atan_bounds(q,n):
    # Alternating Taylor series at positive q < 1.
    s=sum(((-1)**k*q**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
    t=s+(-1)**n*q**(2*n+1)/Q(2*n+1)
    return min(s,t),max(s,t)
a0,a1=atan_bounds(Q(1,5),35)
b0,b1=atan_bounds(Q(1,239),10)
PI=(scalar(16*a0-4*b1)[0],scalar(16*a1-4*b0)[1])
K=div(mul(RHO,PI),scalar(2))
CONST=div(mul(mul(scalar(3),sub(ONE,RHO)),PI),scalar(2))

@lru_cache(None)
def asin_point(z):
    # asin z = sum A_k z^(2k+1), A_{k+1}/A_k=(2k+1)^2/((2k+2)(2k+3)).
    # Positive terms, and successive term ratios are <= z^2.
    if z<0: return neg(asin_point(-z))
    assert z <= C[1]
    zz=(z,z); z2=mul(zz,zz); t=zz; total=ZERO
    for k in range(500):
        total=add(total,t)
        t=div(mul(mul(t,z2),scalar((2*k+1)**2)),scalar((2*k+2)*(2*k+3)))
    tail=div(t,sub(ONE,z2))
    return total[0], total[1]+tail[1]

def asin_iv(z):
    return asin_point(z[0])[0],asin_point(z[1])[1]

@lru_cache(None)
def asin_cx(x): return asin_iv(mul(C,scalar(x)))

LAMBDAS=[Q(i,40) for i in range(18)]
ROOTS={}
for lam in LAMBDAS:
    kl=sub(K,scalar(lam))
    assert kl[0]>C[1]  # holds for every lambda used here
    r2=sub(div(ONE,mul(C,C)),div(ONE,mul(kl,kl)))
    ROOTS[lam]=neg(sqrt(r2))

@lru_cache(None)
def scalar_min(l,u,lam):
    kl=sub(K,scalar(lam))
    def g_at(x): return sub(mul(kl,scalar(x)),asin_cx(x))
    answer=min(g_at(l)[0],g_at(u)[0])
    # g'(x)=kl-c/sqrt(1-c^2*x^2). Its negative root is the
    # only possible interior minimum; its positive root is a maximum.
    root=ROOTS[lam]
    r=(max(root[0],scalar(l)[0]), min(root[1],scalar(u)[1]))
    if r[0]<=r[1]:
        val=sub(mul(kl,r),asin_iv(mul(C,r)))
        answer=min(answer,val[0])
    return answer

@lru_cache(None)
def box_lower(box):
    return max((CONST[0]+sum(scalar_min(l,u,lam) for l,u in box)-scalar(lam)[1],lam)
               for lam in LAMBDAS)

def verify(max_boxes=200000):
    pending=[((Q(-1),Q(1)),)*3]; seen=set()
    accepted=excluded=splits=0; worst=None; leaves=[]
    witness=(Q(-1,3),)*3
    witness_score=add(CONST,sub(mul(K,scalar(sum(witness))),
                              add(add(asin_cx(witness[0]),asin_cx(witness[1])),asin_cx(witness[2]))))
    if witness_score[1]<0:
        raise RuntimeError("REFUTED: symmetric correlations (-1/3,-1/3,-1/3) violate this ratio")
    start=time.monotonic()
    while pending:
        box=tuple(sorted(pending.pop()))
        if box in seen: continue
        seen.add(box)
        if len(seen)>max_boxes:
            raise RuntimeError('Box budget exceeded; inequality NOT certified')
        if sum(u for l,u in box)<-1:
            excluded+=1; continue
        lower,lam=box_lower(box)
        if lower>=0:
            accepted+=1; worst=lower if worst is None else min(worst,lower)
            leaves.append(dict(box=[[str(l),str(u)] for l,u in box],
                               lambda_value=str(lam),lower_bound_scaled=lower))
            continue
        j=max(range(3),key=lambda j:box[j][1]-box[j][0])
        l,u=box[j]; mid=(l+u)/2
        assert l<mid<u
        left=list(box); right=list(box)
        left[j]=(l,mid); right[j]=(mid,u)
        pending.extend([tuple(left),tuple(right)]); splits+=1
    return dict(status='CERTIFIED_BY_EXACT_INTERVAL_CHECKER_NOT_LEAN',
                c='979/1000',rho=str(RHO_Q),domain='[-1,1]^3, a+b+d >= -1',
                visited_boxes=len(seen),accepted_boxes=accepted,
                excluded_boxes=excluded,splits=splits,
                minimum_accepted_lower_bound_scaled=worst,
                scale=S,accepted_leaves=leaves,seconds=round(time.monotonic()-start,3))

if __name__=='__main__':
    print(json.dumps(verify(OPTIONS.max_boxes),indent=2))
