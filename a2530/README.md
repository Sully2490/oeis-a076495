# A076495 a(2530)

Author: Sean Edward Sullivan.

Verification that
**a(2530) = 147573930848551960576 = 2^33 · 17179866653**
(≈ 1.4757 × 10^20). This is an exact term of [OEIS A076495](https://oeis.org/A076495)
("Smallest x such that sigma(x) mod x = n, or 0 if no such x exists").
It is recorded as a comment only: a(2518) is still open, so the b-file cannot
be extended past n = 2517.

`Witness.lean` proves the witness identity σ(X) mod X = 2530 (standard axioms
only). Minimality for x ≤ X was obtained with Max Alekseyev's unmodified
`sigma_linear_eq.sage` ver. 20261029 (arXiv:2601.17832); an independent C sieve
(`seg_sigma.c`) found no solution with x ≤ 10^10. Full details, calibration
logs, and the draft OEIS comment are in `REPORT.md` and `DRAFT_OEIS_COMMENT.md`.

Check this subtree with `sha256sum -c SHA256SUMS` from `a2530/`, or check the
whole repository with `sha256sum -c SHA256SUMS` from the repository root.
