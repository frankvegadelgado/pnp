#!/usr/bin/env python3
"""Exact minimum A/B over ALL gadgets from MAX-3-XOR to MAX CSP({x or y, x, not-x}).

Gadget (B normalised to 1), for b in {0, 1}: nonnegative weights on the constraints
(x), (not x), (x or y) over the source variables x0, x1, x2 and auxiliary variables with

    max over auxiliary values of the satisfied weight = A + [parity of source = b]

for every assignment of the source variables.

Reduction to finitely many auxiliary variables.  Give each auxiliary variable its
witness vector v in {0,1}^8: v[a] is its value in the optimal witness for the source
assignment a.  Two auxiliary variables with the same vector can be identified: every
witness keeps its value (a clause (t or t') becomes the unit clause (t)), and the
identified gadget has fewer assignments, so every upper bound persists.  Hence it
suffices to take ONE auxiliary variable per vector, 256 in total, with fixed witnesses.

The gadgets for b = 0 and b = 1 are independent, and a constant offset is available
((t) and (not t) on one variable always contribute their total weight), so the shared
baseline is max(A_0, A_1).

Symmetry.  The group S3 permuting x0, x1, x2 maps vectors to vectors; averaging a gadget
over S3 gives a gadget with the same A, so weights may be taken constant on orbits of
constraints.  The unknowns are the orbit weights and A.

Method: linear program with constraint generation.  Rows: the witness equalities and the
upper-bound inequalities  sat(sigma) <= A + good(a)  for the assignments sigma found so
far.  Separation: for each source assignment (up to symmetry) a mixed-integer program
over the auxiliary values maximises the satisfied weight.  The LP value is a lower bound
on A at every iteration (a relaxation); when no violated assignment exists and all
separation problems are solved to optimality, it is the exact minimum.

By default (--vectors 40) a random sample of 40 witness vectors, closed under the symmetry, is used
(115 vectors for --seed 1), which bounds A only over gadgets with auxiliary vectors in the sample;
--vectors 0 uses all 256 vectors and treats every gadget, but takes much longer.  The console output is
copied to xor3_bhz_exact_minimum.txt next to this script (emptied at every run).

When the bound passes the threshold, the dual multipliers of the last linear program are rounded to
integers (denominator 10^12) and the three facts that make them a proof are checked in integer
arithmetic: the multipliers sum to at most 10^12, those of inequality rows are nonnegative, and the
combined row has nonnegative coefficients.  The printed certified bound is then exact.

Needs numpy and scipy (>= 1.9); no package install.  Floating point tolerances apply.
"""
import argparse
from fractions import Fraction
import os
import sys
import time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csr_matrix

ALPHA_BHZ = 0.95397
PERMS = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
REPS = [0, 1, 3, 7]                      # orbit representatives of the source assignments


class Tee:
    """Write to the console and to a log file; the file is flushed at every write."""

    def __init__(self, console, log):
        self.console = console
        self.log = log

    def write(self, text):
        self.console.write(text)
        self.log.write(text)
        self.log.flush()
        return len(text)

    def flush(self):
        self.console.flush()
        self.log.flush()


def perm_a(a, pi):
    r = 0
    for i in range(3):
        if (a >> i) & 1:
            r |= 1 << pi[i]
    return r


def perm_vec(v, pi):
    r = 0
    for a in range(8):
        if (v >> a) & 1:
            r |= 1 << perm_a(a, pi)
    return r


def parity_even(a):
    return 1 if bin(a).count("1") % 2 == 0 else 0


class Model:
    def __init__(self, nvec, seed):
        rng = np.random.default_rng(seed)
        if nvec is None:
            vecs = list(range(256))
        else:
            chosen = set(int(v) for v in rng.choice(256, size=nvec, replace=False))
            vecs = sorted({perm_vec(v, p) for v in chosen for p in PERMS})
        self.vecs = vecs
        index = {v: k for k, v in enumerate(vecs)}
        self.nv = 3 + len(vecs)                       # variables: 0..2 source, 3+k auxiliary
        nv = self.nv

        def image(var, pi):
            if var < 3:
                return pi[var]
            return 3 + index[perm_vec(vecs[var - 3], pi)]

        kind, I, J, key_of = [], [], [], []
        for u in range(nv):
            kind.append(0); I.append(u); J.append(0)
            kind.append(1); I.append(u); J.append(0)
        for u in range(nv):
            for w in range(u + 1, nv):
                kind.append(2); I.append(u); J.append(w)
        self.kind = np.array(kind)
        self.I = np.array(I)
        self.J = np.array(J)
        orb_id, orb = {}, np.zeros(len(kind), dtype=np.int64)
        images = {pi: [image(var, pi) for var in range(nv)] for pi in PERMS}
        for c in range(len(kind)):
            if kind[c] < 2:
                key = min((kind[c], images[pi][I[c]]) for pi in PERMS)
            else:
                key = min((2,) + tuple(sorted((images[pi][I[c]], images[pi][J[c]]))) for pi in PERMS)
            orb[c] = orb_id.setdefault(key, len(orb_id))
        self.orb = orb
        self.norb = len(orb_id)

    def witness(self, a):
        sigma = np.zeros(self.nv, dtype=np.int64)
        for i in range(3):
            sigma[i] = (a >> i) & 1
        for k, v in enumerate(self.vecs):
            sigma[3 + k] = (v >> a) & 1
        return sigma

    def sat_orbits(self, sigma):
        s = sigma
        sat = np.where(self.kind == 0, s[self.I],
                       np.where(self.kind == 1, 1 - s[self.I], np.maximum(s[self.I], s[self.J])))
        return np.bincount(self.orb, weights=sat.astype(float), minlength=self.norb)


def separate(model, a, wc, time_limit):
    """max over auxiliary values of the satisfied weight for source assignment a."""
    s = [(a >> i) & 1 for i in range(3)]
    const = 0.0
    alpha = {}
    pairs = []
    for c in np.nonzero(wc > 1e-9)[0]:
        w = wc[c]
        k = model.kind[c]
        i = int(model.I[c])
        j = int(model.J[c])
        if k == 0:
            if i < 3:
                const += w * s[i]
            else:
                alpha[i] = alpha.get(i, 0.0) + w
        elif k == 1:
            if i < 3:
                const += w * (1 - s[i])
            else:
                const += w
                alpha[i] = alpha.get(i, 0.0) - w
        else:
            if j < 3:
                const += w * (s[i] | s[j])
            elif i < 3:
                if s[i]:
                    const += w
                else:
                    alpha[j] = alpha.get(j, 0.0) + w
            else:
                pairs.append((i, j, w))
    tvars = sorted(set(alpha) | {i for i, _, _ in pairs} | {j for _, j, _ in pairs})
    if not tvars:
        return const, {}, True
    pos = {v: n for n, v in enumerate(tvars)}
    nt, npair = len(tvars), len(pairs)
    cost = np.concatenate([[-alpha.get(v, 0.0) for v in tvars], [-w for _, _, w in pairs]])
    integrality = np.concatenate([np.ones(nt), np.zeros(npair)])
    bounds = Bounds(np.zeros(nt + npair), np.ones(nt + npair))
    if npair:
        rows, cols, vals = [], [], []
        for r, (i, j, _) in enumerate(pairs):
            rows += [r, r, r]
            cols += [nt + r, pos[i], pos[j]]
            vals += [1.0, -1.0, -1.0]
        cons = LinearConstraint(csr_matrix((vals, (rows, cols)), shape=(npair, nt + npair)),
                                -np.inf, 0.0)
    else:
        cons = None
    res = milp(cost, constraints=cons, integrality=integrality, bounds=bounds,
               options={"time_limit": float(time_limit)} if time_limit > 0 else {})
    if res.x is None:
        return None, {}, False
    t = {v: int(round(res.x[pos[v]])) for v in tvars}
    return const - res.fun, t, res.status == 0


def certify(model, good, eq_rows, eq_rhs, ub_rows, ub_rhs, lp, thr_exact):
    """Exact lower bound on A from the dual of the relaxation, checked in integer arithmetic.

    Rows (-A + s.w <= g_k) are valid for every assignment k; the witness rows (-A + s.w = g_a)
    are equalities.  For integers m_k (m_k >= 0 on inequality rows, any sign on equality rows)
    with  sum m_k <= D  and  c = sum m_k s_k >= 0  componentwise,  w >= 0 and A >= 0 give
        A >= (sum m_k / D) A >= (c.w - sum m_k g_k) / D >= -(sum m_k g_k) / D.
    The float duals of the LP are scaled, rounded to integers, and completed with two valid rows
    (all auxiliary variables 1 / all 0) that make c nonnegative; the three conditions are then
    verified exactly.  Returns the Fraction -(sum m_k g_k)/D, or None if a check fails."""
    D = 10 ** 12
    sub = np.rint(np.array(ub_rows)[:, 1:]).astype(np.int64)
    gub = [int(round(g)) for g in ub_rhs]
    seq = np.rint(np.array(eq_rows)[:, 1:]).astype(np.int64)
    geq = [int(round(g)) for g in eq_rhs]
    y = np.maximum(-np.asarray(lp.ineqlin.marginals, dtype=float), 0.0)
    z = -np.asarray(lp.eqlin.marginals, dtype=float)
    tot = float(y.sum() + z.sum())
    if not tot > 0:
        return None
    extra = None                                   # two valid rows whose sum is positive on every orbit
    for a in (1, 2, 4, 3, 5, 6, 0, 7):
        rows = []
        for bit in (1, 0):
            sg = model.witness(a)
            sg[3:] = bit
            rows.append(np.rint(model.sat_orbits(sg)).astype(np.int64))
        if (rows[0] + rows[1] > 0).all():
            extra = (rows, int(good(a)))
            break
    if extra is None:
        return None
    for eps in (1e-6, 1e-5, 1e-4, 1e-3):
        f = (1.0 - 2.0 * eps) / tot
        m_ub = [int(round(v * f * D)) for v in y]
        m_eq = [int(round(v * f * D)) for v in z]
        rem = D - sum(m_ub) - sum(m_eq)
        if rem < 2:
            continue
        m1 = rem // 2
        m0 = rem - m1
        S = np.vstack([sub, seq, extra[0][0], extra[0][1]])
        m = m_ub + m_eq + [m1, m0]
        g = gub + geq + [extra[1], extra[1]]
        if sum(m) != D or min(m_ub) < 0 or m1 < 0 or m0 < 0:
            continue
        if sum(abs(v) for v in m) * int(S.max()) >= 2 ** 62:
            continue
        c = np.array(m, dtype=np.int64) @ S
        if (c < 0).any():
            continue
        bound = Fraction(-sum(mi * gi for mi, gi in zip(m, g)), D)
        if bound > thr_exact:
            return bound
    return None


def solve_pattern(model, b, thr, args, thr_exact):
    rng = np.random.default_rng(args.seed + b)
    good = lambda a: parity_even(a) if b == 0 else 1 - parity_even(a)
    nvar = 1 + model.norb
    cost = np.zeros(nvar)
    cost[0] = 1.0
    eq_rows, eq_rhs = [], []
    ub_rows, ub_rhs = [], []
    for a in REPS:
        eq_rows.append(np.concatenate([[-1.0], model.sat_orbits(model.witness(a))]))
        eq_rhs.append(float(good(a)))

    def add_cut(a, sigma):
        ub_rows.append(np.concatenate([[-1.0], model.sat_orbits(sigma)]))
        ub_rhs.append(float(good(a)))

    for a in REPS:
        for n in range(args.seed_cuts):
            sigma = model.witness(a)
            p = (0.1, 0.3, 0.5, 0.7, 0.9)[n % 5]
            sigma[3:] = (rng.random(model.nv - 3) < p).astype(np.int64)
            add_cut(a, sigma)

    status = "iteration limit"
    A = 0.0
    it = 0
    while args.max_iter == 0 or it < args.max_iter:
        it += 1
        lp = linprog(cost, A_ub=np.array(ub_rows) if ub_rows else None,
                     b_ub=np.array(ub_rhs) if ub_rhs else None,
                     A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs),
                     bounds=[(0, None)] * nvar, method="highs")
        if lp.status != 0:
            status = "LP status %d: %s" % (lp.status, lp.message)
            break
        A = lp.x[0]
        w_orb = lp.x[1:]
        if A >= thr + 1e-6:
            status = "lower bound above threshold"
            break
        wc = w_orb[model.orb]
        found, all_proven, worst = False, True, 0.0
        for a in REPS:
            val, t, proven = separate(model, a, wc, args.oracle_time)
            if val is None:
                all_proven = False
                continue
            if not proven:
                all_proven = False
            viol = val - (A + good(a))
            worst = max(worst, viol)
            if viol > 1e-7:
                sigma = model.witness(a)
                sigma[3:] = (rng.random(model.nv - 3) < 0.5).astype(np.int64)
                for v, bit in t.items():
                    sigma[v] = bit
                add_cut(a, sigma)
                found = True
        print("  b=%d iter %d  A_LP=%.6f  cuts=%d  worst violation=%.2e" %
              (b, it, A, len(ub_rows), worst))
        sys.stdout.flush()
        if not found:
            status = "exact minimum" if all_proven else "no violation found, separation not proven optimal"
            break
    cert = None
    if status == "lower bound above threshold":
        cert = certify(model, good, eq_rows, eq_rhs, ub_rows, ub_rhs, lp, thr_exact)
    return A, status, (wc if status == "exact minimum" else None), cert


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--alpha", type=float, default=ALPHA_BHZ, help="ratio of the algorithm for the target")
    ap.add_argument("--pattern", choices=["0", "1", "both"], default="both")
    ap.add_argument("--vectors", type=int, default=40,
                    help="use a random sample of N witness vectors, closed under symmetry "
                         "(default 40, which gives 115 vectors with --seed 1); 0 uses all 256")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--seed-cuts", type=int, default=100, help="random initial cuts per source assignment")
    ap.add_argument("--max-iter", type=int, default=1000, help="0 = no limit")
    ap.add_argument("--oracle-time", type=float, default=120.0, help="seconds per separation MILP; 0 = no limit")
    ap.add_argument("--show", action="store_true", help="print the gadget if A is below the threshold")
    ap.add_argument("--output", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                     "xor3_bhz_exact_minimum.txt"),
                    help="text file that receives a copy of the console output; emptied at every run")
    args = ap.parse_args()
    log = open(args.output, "w", encoding="utf-8")      # "w" empties the file at every run
    sys.stdout = Tee(sys.stdout, log)
    sys.stderr = Tee(sys.stderr, log)

    thr = (args.alpha - 0.5) / (1.0 - args.alpha)
    alpha_q = Fraction(repr(args.alpha))
    thr_exact = (alpha_q - Fraction(1, 2)) / (1 - alpha_q)
    print("alpha = %.8f   threshold A/B < %.6f" % (args.alpha, thr))
    t0 = time.time()
    model = Model(None if args.vectors in (0, 256) else args.vectors, args.seed)
    print("auxiliary variables: %d   constraints: %d   orbits: %d   [%.1fs]" %
          (len(model.vecs), len(model.kind), model.norb, time.time() - t0))
    patterns = [0, 1] if args.pattern == "both" else [int(args.pattern)]
    results = []
    for b in patterns:
        A, status, wc, cert = solve_pattern(model, b, thr, args, thr_exact)
        print("pattern b=%d: A = %.6f  (%s)" % (b, A, status))
        if cert is not None:
            print("  certificate checked in exact integer arithmetic: A >= %.6f > %.6f" % (float(cert), thr))
        elif status == "lower bound above threshold":
            print("  no exact certificate obtained: the bound above is floating-point only")
        results.append((A, status, cert))
        if args.show and wc is not None and A < thr - 1e-6:
            for c in np.nonzero(wc > 1e-9)[0]:
                names = ["x%d" % v if v < 3 else "t%s" % format(model.vecs[v - 3], "08b")
                         for v in (int(model.I[c]), int(model.J[c]))]
                k = model.kind[c]
                text = names[0] if k == 0 else ("~" + names[0] if k == 1 else names[0] + " | " + names[1])
                print("    %.6f  (%s)" % (wc[c], text))
    A = max(r[0] for r in results)
    exact = all(r[1] == "exact minimum" for r in results)
    above = any(r[1] == "lower bound above threshold" for r in results)
    print("shared A/B %s %.6f" % (">=" if (above or not exact) else "=", A))
    scope = "" if len(model.vecs) == 256 else (
        " whose auxiliary witness vectors lie in the sampled set of %d vectors (not all 256)"
        % len(model.vecs))
    certified = any(r[2] is not None for r in results)
    if certified:
        print("A certified lower bound above the threshold (exact integer arithmetic): "
              "no gadget%s with A/B < %.6f exists." % (scope, thr))
    elif above:
        print("A floating-point lower bound above the threshold, without exact certificate: "
              "no gadget%s with A/B < %.6f exists up to floating-point tolerance." % (scope, thr))
    elif exact and A < thr - 1e-6:
        print("A GADGET%s BELOW THE THRESHOLD EXISTS." % scope)
    elif exact:
        print("Exact minimum%s is not below the threshold." % scope)
    else:
        print("Inconclusive: raise --oracle-time or --max-iter.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
