#!/usr/bin/env python3
"""Completeness c of the BHZ matching distribution Theta_1 for MAX CSP({x or y, not x}).

Source: Brakensiek, Huang, Zwick, "Tight approximability of MAX 2-SAT and relatives, under UGC",
Section 4.2 (Propositions 4.5 and 4.6) and Theorem 4.4.

  b*   in [b0 - eps, b0 + eps],  b0 = -0.1824167935, eps = 1e-6          (Theorem 4.4)
  gamma* in [0.9539798, 0.95398]                                         (Theorem 4.4)
  rho = -(1 + b*) / (1 - b*)
  p2/p1 = Phi( sqrt((1 - rho)/(1 + rho)) * Phi^{-1}( gamma* (1 + b*) / 2 ) ),  p1 + p2 = 1
  c = Value(Theta_1) = p1 + p2 (1 - b*) / 2,   soundness s = gamma* c

The script evaluates c on a grid of the box (b*, gamma*), prints the minimum, and compares it with
the floor 229/250 used in PNP.CitedResults.  It uses only the Python standard library.
Usage:  python experiments/bhz_completeness.py [grid_points_per_axis]
"""
import sys
from statistics import NormalDist

N = NormalDist()
B0, EPS = -0.1824167935, 1e-6
G_LO, G_HI = 0.9539798, 0.95398
FLOOR = 229 / 250


def completeness(b, g):
    rho = -(1 + b) / (1 - b)
    q = N.cdf(((1 - rho) / (1 + rho)) ** 0.5 * N.inv_cdf(g * (1 + b) / 2))
    p1 = 1 / (1 + q)
    p2 = q / (1 + q)
    return p1 + p2 * (1 - b) / 2


def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 21
    vals = []
    for i in range(k):
        b = B0 - EPS + 2 * EPS * i / (k - 1)
        for j in range(k):
            g = G_LO + (G_HI - G_LO) * j / (k - 1)
            vals.append((completeness(b, g), b, g))
    lo, hi = min(vals), max(vals)
    print(f"grid {k} x {k} over b* in [{B0 - EPS}, {B0 + EPS}], gamma* in [{G_LO}, {G_HI}]")
    print(f"c(b0, gamma*=0.95397990) = {completeness(B0, 0.9539799):.10f}")
    print(f"min c = {lo[0]:.10f} at b*={lo[1]:.10f}, gamma*={lo[2]:.10f}")
    print(f"max c = {hi[0]:.10f}")
    print(f"floor 229/250 = {FLOOR:.10f}; min c - floor = {lo[0] - FLOOR:.3e}")
    print("c >= 229/250 on the whole grid" if lo[0] >= FLOOR else "FLOOR VIOLATED on the grid")
    sm = max(g * c for c, _, g in vals)
    print(f"max soundness gamma*c = {sm:.10f}; (1-s)/(1-c) at the minimum c with gamma*={lo[2]:.7f}: "
          f"{(1 - lo[2] * lo[0]) / (1 - lo[0]):.6f} (needs > 25/18 = {25 / 18:.6f})")
    print("This is a floating-point evaluation, not an interval-arithmetic certificate.")


if __name__ == "__main__":
    main()
