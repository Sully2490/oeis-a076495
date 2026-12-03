# REPORT — A076495 a(2530)

Date: 2026-12-03 (America/New_York, ET).
This subtree records the verification of a(2530) for [OEIS A076495](https://oeis.org/A076495).
Author: Sean Edward Sullivan.
The corresponding OEIS `%C` comment has not been submitted; it is held until pending drafts #44–#47 on A076495 are approved.

Tags: [PROVED] exact arithmetic/Lean; [TESTED] computed here; [LOG] taken from a log file; [ASSUMED] depends on third-party software correctness.

## Result
**a(2530) = 147573930848551960576 = 2^33 · 17179866653 (≈ 1.4757 × 10^20; < 1.4758 × 10^20)**, exact value, with minimality resting on Alekseyev's software above 10^10.
* [PROVED] sigma(X) = (2^34−1)(2^34−2530) = 2X + 2530, hence sigma(X) mod X = 2530 (2530 < X). 17179866653 = 2^34 − 2531 is prime. Checked with sympy, PARI/GP and Lean 4 (`Witness.lean`, run here: axioms `[propext, Classical.choice, Quot.sound]` only).
* [TESTED][LOG] Exhaustive run `sigma(x) = k·x + 2530`, k = 1..12, x ≤ U = X exactly: output `EXT c=2530 U=10^21 KMAX=12 min=147573930848551960576 nsol=1 sols=[147573930848551960576] spurious=0 family=-`, `EXTDONE n=1 resolved=1 unresolved=0`, rc = 0, no family WARNING, no UNKNOWNWARN. So no x < X has sigma(x) mod x = 2530 [ASSUMED: correctness of the solver]. (k ≤ 7 would suffice by Robin's bound; 12 run.) Inclusive bound confirmed: X itself was returned.
* [TESTED] Independent second method: segmented sigma sieve (`seg_sigma.c`, no Sage/PARI) over all x ≤ 10^10: **no hit for residue 2530 (and none for 2518)**; 18/18 first hits for residues 2500..2517 equal the live b-file. A separate linear sieve covered x ≤ 2·10^8 (same conclusion). Above 10^10 the claim rests on the Alekseyev software only (as for a(898)).
* An earlier mis-copied decimal 147573930773156593664 is wrong; the correct product is 147573930848551960576 [PROVED].
* Publishable form: **%C comment only** (the b-file cannot be extended past 2517 while a(2518) ≤ 1.0142·10^31 is unresolved). Draft text: `DRAFT_OEIS_COMMENT.md`.

## What was done
1. Source-pack integrity was checked (`sha256sum -c` exit 0) before any compute [TESTED].
2. Prior-art search of the live OEIS entry, its revision history, pending drafts, the b-file, SeqFan, GitHub (including jeffsponaugle/Mathpub and this repository), MathOverflow, and public web: **no prior verification of a(2530)** [TESTED]. Live OEIS at the time of the run: published revision #43; pending drafts #44/#45 (Sean Edward Sullivan, a(5) > 10^40) and #46/#47 (Michel Marcus, Pomerance link http→https) — left untouched; no mention of a(2530) or a(2518); b-file n = 1..2517. Re-checked at 05:00 ET: unchanged.
3. Pre-flight: `sigma_linear_eq.sage` ver. 20261029, sha256 `9a1be725991cbcb0dc39a718b1f4e0d47f9bf24d5cea2ac3728d33395007bf47`, used unmodified [TESTED]. Driver `ext_driver.sage` sha256 `45f8f7f206bf14f1c39d6cad2c1168a6c2a35a621816a9f7ec69fd964eb87b10` (unmodified). GAP engine: log line `WARNING: using GAP engine for modular roots` in every run [LOG]. Workers: 2 for the main run and 1 for the concurrent c = 1510 control (`nice -n 10`).
4. Calibration [TESTED][LOG] (`logs/ctl1_U12.log`, U = 10^12, k = 1..8): c = 2514→524055, 2517→4155, 2498→3270656, 2406→136807972864, 2410→34043723776, 2446→34039005184, 2094→1165610985, 1002→8524201984, 530→528171008: **9/9 equal the b-file**; negative control c = 898 → UNRES at 10^12 (true a(898) = 1.4·10^14). Same-scale control (`logs/ctl2_c1510_Uexact.log`): c = 1510 at U = 147573939610285244416, k = 1..12 → min = 147573939610285244416 = b-file a(1510) (t = 1034.6 s under load). The control ran concurrently with the main run (started 04:41:44 ET, after the 10^12 controls passed).
5. Main run: `UFULL=147573930848551960576 N_CPU=2 ./run_job.sh main_c2530_exact 21 12 2530` → t = 533.3 s, finished 04:51:13 ET (`logs/main_c2530_Uexact.log`). The intermediate 10^12 / 10^16 / 10^20 sweeps were unnecessary because the exact-U run at X already covers every x ≤ X.
6. External actions: this subtree is the public record on GitHub. No OEIS edit and no SeqFan post were made.

## Checklist
1. Track check — **PASS** (OEIS / SeqFan only).
2. Claim check — **PASS**: exact value "a(2530) = X" (witness plus minimality for x ≤ X); existence is proved by the witness, so "if it exists" is not needed. The decimal 1.4757e20 is an upper-bound rounding (< 1.4758e20).
3. Range and ID check — **PASS**: A076495, OFFSET 1; n = 2530 is outside the b-file 1..2517 (not added); the decimal X matches sympy, PARI, and Lean; the mis-copied decimal is flagged.
4. Honesty check — **PASS with caveat**: minimality above 10^10 rests on Alekseyev's software (credited verbatim, "obtained with the software by Alekseyev (2026)") — [ASSUMED] correct; b-file credit to Sponaugle and Johnson is already on the entry; a(2518) is still open.
5. Duplicate check — **PASS** as of 05:00 ET (no published or pending edit, and no other repository, covers a(2530)). Re-check immediately before any OEIS submission.
6. Policy check — **PASS**: real name `_Sean Edward Sullivan_`; artifacts in `a2530/`; the OEIS comment is held until drafts #44–#47 are approved.
7. Hash check — **PASS**: `a2530/SHA256SUMS` and the repository-root `SHA256SUMS` were written after the last edit of this subtree; both `sha256sum -c` checks exit 0.

## Open items
* Submit the `%C` comment in `DRAFT_OEIS_COMMENT.md` only after drafts #44–#47 are approved (or fold it in only with an explicit decision to do so). Consider telling Jeff Sponaugle first, since his b-file stops at 2517.
* Other unresolved residues with known family upper bounds can use the same pipeline; a(2518) (≤ 1.0142·10^31) remains out of reach by the same method.

## Ratchet
* **Trap caught:** an earlier write-up quoted a wrong decimal (147573930773156593664 ≠ 2^33·17179866653); also a stale "no pending edits" snapshot — by run time the entry had four pending draft revisions (#44–#47, one by an OEIS editor). Both were caught by recomputing the product and re-fetching /draft and /history before the compute and again before reporting. Secondary trap: load average 11–23 made the same-scale control 5.5× slower than an earlier unloaded 188 s run; timing is not a correctness signal.
* **Rule:** never trust a decimal copied into a brief: recompute it from the factorization in two engines; and re-fetch the live entry's /draft and /history immediately before the compute and before declaring the result submit-ready.
* **Reusable artifact:** `run_job.sh` (wrapper over the unmodified driver with local logs), `seg_sigma.c` (second-method sieve), and `logs/` with the calibration set (9 controls plus c = 1510 at the exact bound).
