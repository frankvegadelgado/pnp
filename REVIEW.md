# Paper review

The paper proves a conditional P = NP consequence, not an unconditional proof.
The missing restricted gap-hardness reduction is not supplied by Håstad's
hardness theorem for general OXR instances or by the gadget's syntax.

Edits outside the protected Lean section:

- Added Zwick's 1999 Outward rotations reference, the source used by the
  outward-rotation route in the accompanying code, and Mahajan--Ramesh's
  published derandomization reference.
- Used the conservative deterministic 0.908 guarantee, sufficient for the
  gadget's 0.977 ratio, while retaining credit for BHPZ's later improvement.
- Corrected Håstad's specific OXR citation to Theorem 6.18, Section 6.1.
- Required nonempty outputs in the restricted gap hypothesis. Otherwise the
  empty instance satisfies both value inequalities and the strict separation
  proof fails. Handled the empty case separately in the ratio proof.
- Clarified the 15/16 floor, the obstruction to transferring the usual gap,
  and the necessary completeness bound y > 1875/1954.
- Added the converse construction showing that the restricted hypothesis is
  equivalent to P = NP in the presence of the cited deterministic algorithm.
  The four-clause source no-instance has exactly three satisfied clauses
  under every assignment; its gadget image has optimum fraction 15/16.

The Formal Verification in Lean 4 section, including the remainder of the
TeX file after that heading, is byte-for-byte unchanged. All 145 Lean source
files are unchanged. Updating that section is left to the author as requested.
No claim of a completed machine-level formalization has been added.

Validation: citation keys, labels, references, and environment nesting were
checked without compiling LaTeX. Exact rational calculations and all eight
assignments of the fixed converse witness were checked independently.
No PDF was generated.

Sources checked:

- Uri Zwick, author-hosted STOC 1999 proceedings paper, Theorem 4.1 and the
  following derandomization paragraph:
  https://www.cs.tau.ac.il/~zwick/papers/outward-rotation-STOC.ps.gz
- Johan Håstad, Some Optimal Inapproximability Results, JACM 48(4), 2001,
  Section 6.1, Theorem 6.18 (printed page 842):
  https://doi.org/10.1145/502090.502098
- Sanjeev Mahajan and H. Ramesh, SIAM Journal on Computing 28(5), 1999,
  pages 1641--1663:
  https://doi.org/10.1137/S0097539796309326
