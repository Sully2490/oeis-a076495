# OEIS A076495: Lean 4 structure theorems and computational bounds

Author: Sean Edward Sullivan.

[OEIS A076495](https://oeis.org/A076495) (revision #43, %O 1,1):
*"Smallest x such that sigma(x) mod x = n, or 0 if no such x exists."*
The remaining open case is n = 5, where no solution is known. The value a(898) is known exactly.
The current OEIS comments for these cases include:
- "10^11 < a(898) <= 140729946996736" (Donovan Johnson, Sep 28 2013);
- "a(898) > 10^13 and the same bound holds for a(5), if it exists" (Giovanni Resta, Apr 02 2014);
- "a(5) > 1.5*10^14, if it exists" (Jud McCranie, Jun 02 2019);
- "a(898) = 140729946996736 = 2^23*16776317, the upper bound given by Donovan Johnson (minimality for x <= 10^20 obtained with the software by Alekseyev (2026))" (Sean Edward Sullivan, Dec 01 2026);
- "a(5) > 10^36, if it exists (obtained with the software by Alekseyev (2026))" (Sean Edward Sullivan, Dec 01 2026).

This repository also records a later computation giving a(5) > 10^40, if it exists (section 2).

This repository contains two independent pieces:
1. a Lean 4 formalization: the definition, small-term checks, and structural theorems about any solution of σ(x) ≡ 5 (mod x);
2. logs of runs of Max Alekseyev's program `sigma_linear_eq.sage`, ver. 20261029, used unmodified.

## 1. Lean 4 formalization

The entry file is `A076495/Summary.lean`, about 140 lines. It holds the definition, the statements, and the test lemmas.
The definition of `a` is copied from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
`FormalConjectures/OEIS/76495.lean` (Apache-2.0):

```lean
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ x, 0 < x ∧ (sigma 1 x : ℕ) % x = n then Nat.find h else 0
```

What is proved, with no `sorry`, no `native_decide`, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`:

- **Tests of the definition.**
  - `a_1` … `a_29` (every n ≤ 29 except 5) prove each value and its minimality. They match the OEIS b-file.
  - `a_eq_zero_iff` shows that the value 0 means exactly that no solution exists.
- **a(898).** `a_898_le` proves 0 < a(898) ≤ 140729946996736 = 2^23·16776317.
- **Parity split** (`split`): every solution of σ(x) mod x = 5 is m², 2m², or an odd non-square.
- **Odd non-square solutions, with no bound on x** (`odd_shape`, `odd_shape2`). Write k = σ(x) div x. Then:
  - k is odd and k ≥ 3;
  - ω(x) ≥ 8 and x ≥ 111546435;
  - x is not a prime power;
  - if 3 ∤ x, then ω(x) ≥ 33 and x ≥ 5·7⋯149 ≈ 2.49·10^56;
  - if 5 ∤ x, then ω(x) ≥ 16 and x ≥ 3·7·11⋯61 ≈ 1.17·10^22;
  - if k ≥ 5, then ω(x) ≥ 54 and x ≥ 3·5⋯257 ≈ 8.26·10^102;
  - if k = 3, then x ≡ 1 (mod 4) and 4 | σ(x);
  - if k = 3 and x = p^e·m² with p prime, p ∤ m and e odd, then p ≡ 1 (mod 4) and e ≡ 3 (mod 4).
- **Search reduction** (`reduction`). This describes exactly which candidates the computer searches up to 10^20 must check.

The general lemmas are in `A076495/Structure.lean`:
- `omega_lower`, `odd_three_abundant`, `odd_three_abundant_not_three`, `odd_three_abundant_not_five` and `odd_five_abundant` (abundancy bounds);
- `odd_sigma_mod_four`, `k3_mod_four` and `euler_form_mod_four` (mod-4 results).

Each ω bound is the best that the product ∏ p/(p−1) can give: adding one more prime pushes the product past the threshold.
`verify.sh` recomputes these products exactly, and `negctl/NegTest2.lean` must fail to compile.
The classical abundancy argument behind these bounds is standard. The Lean files are a formal check of it, not a claim that it is new.

**Not proved here:** a(5) = 0, a(5) > 10^40, and the minimality of a(898). Those statements rest on computation (section 2).

Build and check (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`):
```
lake exe cache get   # optional: download prebuilt Mathlib
./verify.sh          # lake build, source scan, #print axioms, negative controls, cross-checks; writes VERIFICATION.log
```
`VERIFICATION.log` records the run of 2026-12-01:
- the build succeeded;
- all 106 `#print axioms` checks show standard axioms only;
- all three negative controls behave as expected.

## 2. Computation with sigma_linear_eq.sage, ver. 20261029

The program is `sigma_linear_eq.sage` from
[maxale/multiplicative_functions](https://github.com/maxale/multiplicative_functions), ver. 20261029,
commit `0fbef16b66851cd575643f79ebb4d9465468d7ac`, file sha256
`9a1be725991cbcb0dc39a718b1f4e0d47f9bf24d5cea2ac3728d33395007bf47`. It was used unmodified.
It ran under SageMath 10.7 on two x86-64 Linux machines. The function `res_solve_sigma_abc(1, k, c, U, refs=False)` solves σ(n) = k·n + c for n ≤ U.
The logs in `logs/` are copied verbatim:

| Log | Result | sha256 |
|---|---|---|
| `logs/c898_20261029.log` | c = 898, U = 10^20, k = 1..12: least solution with σ(n) mod n = 898 is **140729946996736** (next: 36028676357226496) | `6606173d36f3a0098bd49328818f77b72cb5ac266b39e5213cd488fa8492da69` |
| `logs/c5_20261029_32-36.log` | c = 5, U = 10^32, 10^34, 10^36, k = 1..16: **no solutions**, so a(5) > 10^36 if it exists | `d126d1d12f480fea10ad3dc5d99b9ba5c7f5de4df6749511df2f591445604247` |
| `logs/c5_20261029_38-42_workstation.log` | c = 5, U = 10^38 and 10^40, k = 1..16: **no solutions**, so a(5) > 10^40 if it exists (24 Sage threads, GAP engine; U = 10^40 timings: k = 1: 0.1s, k = 2: 220.9s, k = 3: 35043.0s, k = 4: 0.2s, k = 5..8: 0.1s, k = 9..16: 0.0s) | `d6867c1510ff420c14b253bdd1ab96546353c71ac3b682147618d278b43ea9f9` |
| `logs/calib_all_20261029_997.log` | calibration: for each c in 2..1000 except 5 and 898, the least solution found up to the b-file value a(c) equals a(c); **997/997 OK** | `aacba043d3f3eb6256f066f5e290efc8ae48314a65a4f1f5f2db54ca34833154` |

Notes:
- **The k ranges are enough.** Robin (1984) proved that σ(n)/n < e^γ·log log n + 0.6483/log log n for n ≥ 3. This gives σ(n)/n < 9 for n ≤ 10^40, so k ≤ 8 covers every case.
- **The 10^38 and 10^40 runs** used 24 Sage threads on a second machine; the earlier 10^32–10^36 and a(898) runs used 2 Sage threads on the first machine. Both used the GAP modular-root engine.
- **No 10^42 bound is claimed.** The file `logs/c5_20261029_38-42_workstation.log` also contains a partial U = 10^42 start (k = 1 finished with 0 solutions in 0.1s; k = 2 was stopped before completion). That search was not finished.
- **Three calibration residues need extra handling.** For c = 56, 360 and 992 the program reports an infinite family M·p instead of listing solutions. The calibration driver evaluates the least member of that family; these are the `FAMILY` lines in the log.
- **One Sage fix was needed.** A small wrapper patched one Cython setting inside the running process so the program's built-in Cython code compiles under Sage 10.7 / Cython 3.3.2. The program file itself was not changed, as its sha256 is recorded in the logs.
- **This is a computation, not a proof.** Each bound comes from a run on a single machine. The program's probable-prime tests are trusted, not proved.
- **Independent check of part of the range.** Separate C and PARI/GP searches (not included here) reproduced the n ≤ 10^20 square and twice-square part of the search.

## 3. References
- OEIS A076495, revision #43 (comments by D. Johnson 2012–2013, G. Resta 2014, J. McCranie 2019, S. E. Sullivan 2026), the original b-file by D. Johnson (n = 1..1000), and the live extended b-file by J. Sponaugle (n = 1..2517; terms 1..1000 from D. Johnson, a(898) confirmed by S. E. Sullivan).
- C. Pomerance, On the congruences σ(n) ≡ a (mod n) and n ≡ a (mod φ(n)), Acta Arith. 26 (1975) 265–272.
- A. Anavi, P. Pollack, C. Pomerance, On congruences of the form σ(n) ≡ a (mod n), Int. J. Number Theory 9 (2013) 115–124.
- M. A. Alekseyev, Computing bounded solutions to linear Diophantine equations with the sum of divisors,
  arXiv:2601.17832 (2026). This is the method behind `sigma_linear_eq.sage`; the paper does not discuss A076495.
- G. Robin, Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann, J. Math. Pures Appl. 63 (1984) 187–213.
- OEIS A119240: the least odd k with σ(k)/k ≥ 3 is 1018976683725.
- google-deepmind/formal-conjectures, `FormalConjectures/OEIS/76495.lean`.

## 4. Files and checksums
`data/b076495.txt` is Donovan Johnson's OEIS b-file for A076495 (n = 1..1000; a(898) is recorded there as 0). It is taken from oeis.org under the OEIS End-User License (CC BY-SA 4.0) and is used by `verify.sh`. The live OEIS b-file at revision #43 is Jeff Sponaugle's extended table (n = 1..2517), with a(898) = 140729946996736.
`SHA256SUMS` covers every tracked file. Check it with `sha256sum -c SHA256SUMS`.

---

*Jesus Christ is King.*
