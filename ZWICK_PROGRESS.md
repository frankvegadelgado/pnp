# Current status: mission optimizer interface verified; mission incomplete

Read `zwick/SDP_OPTIMIZATION_INTERFACE.md` for the latest work. The mission's
actual diagonal/local constraints and objective now feed the separation
oracle. Affine coordinates, integral witnesses and an additive accuracy
budget are proved. The strict audit passed for 68 selected declarations,
and 39 exact runtime cases passed.

The global optimizer and its polynomial TM2 proof remain incomplete, as does
the deterministic rounding machine. Sixteen bisections are only the required
threshold-search width budget; correct global level decisions are not proved.
No new admissions were introduced, and both original BHPZ holes remain.
