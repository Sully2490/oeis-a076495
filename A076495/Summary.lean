import A076495.Main
import A076495.Structure

/-!
# A076495 — entry file (definitions, OEIS tests, main statements)

OEIS A076495 (fetched 2026-11-29, %I #34): "Smallest x such that sigma(x) mod x = n, or 0 if no
such x exists."  %O 1,1.  `a` below is copied verbatim (up to line breaks) from google-deepmind/formal-conjectures
`FormalConjectures/OEIS/76495.lean` (Apache-2.0).  `σ x` abbreviates `sigma 1 x` (sum of divisors).
Proofs of the restated theorems live in `Parity`, `Abundancy`, `OddK3`, `Pruning`, `Even`, `Main`,
`Structure`; each statement here is checked against that proof by `:=`.
-/

open ArithmeticFunction

namespace A076495

open Classical in
/-- Smallest positive integer x such that σ₁(x) mod x = n, or 0 if no such x exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ x, 0 < x ∧ (sigma 1 x : ℕ) % x = n then Nat.find h else 0

/-! ## Definition sanity -/

theorem a_eq_of {n x : ℕ} (hx : 0 < x) (h : σ x % x = n)
    (hmin : ∀ y < x, 0 < y → σ y % y ≠ n) : a n = x := by
  classical
  have hex : ∃ x, 0 < x ∧ (sigma 1 x : ℕ) % x = n := ⟨x, hx, h⟩
  unfold a; rw [dif_pos hex, Nat.find_eq_iff]
  exact ⟨⟨hx, h⟩, fun y hy ⟨hy0, hy'⟩ => hmin y hy hy0 hy'⟩

theorem a_le_of {n x : ℕ} (hx : 0 < x) (h : σ x % x = n) : a n ≠ 0 ∧ a n ≤ x := by
  classical
  have hex : ∃ x, 0 < x ∧ (sigma 1 x : ℕ) % x = n := ⟨x, hx, h⟩
  unfold a; rw [dif_pos hex]
  exact ⟨Nat.pos_iff_ne_zero.1 (Nat.find_spec hex).1, Nat.find_min' hex ⟨hx, h⟩⟩

/-- The "0 if no such x" convention is unambiguous: a solution is always positive. -/
theorem a_eq_zero_iff (n : ℕ) : a n = 0 ↔ ¬ ∃ x, 0 < x ∧ σ x % x = n := by
  classical
  unfold a
  split_ifs with h
  · exact ⟨fun h0 => absurd h0 (Nat.find_spec h).1.ne', fun hn => absurd h hn⟩
  · exact ⟨fun _ => h, fun _ => rfl⟩

theorem a_spec (n : ℕ) (h : a n ≠ 0) : 0 < a n ∧ σ (a n) % a n = n := by
  classical
  have hex : ∃ x, 0 < x ∧ (sigma 1 x : ℕ) % x = n := by
    by_contra hc; exact h ((a_eq_zero_iff n).2 hc)
  unfold a; rw [dif_pos hex]; exact Nat.find_spec hex

/-! ## OEIS data, n = 1..29 except 5 (b076495.txt, sha256 2fae6eb5…): value and minimality -/

theorem a_1 : a 1 = 2 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_2 : a 2 = 20 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_3 : a 3 = 4 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_4 : a 4 = 9 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_6 : a 6 = 25 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_7 : a 7 = 8 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_8 : a 8 = 10 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_9 : a 9 = 15 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_10 : a 10 = 14 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_11 : a 11 = 21 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_12 : a 12 = 24 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_13 : a 13 = 27 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_14 : a 14 = 22 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_15 : a 15 = 16 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_16 : a 16 = 26 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_17 : a 17 = 39 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_18 : a 18 = 208 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_19 : a 19 = 36 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_20 : a 20 = 34 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_21 : a 21 = 51 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_22 : a 22 = 38 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_23 : a 23 = 57 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_24 : a 24 = 112 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_25 : a 25 = 95 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_26 : a 26 = 46 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_27 : a 27 = 69 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_28 : a 28 = 48 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
theorem a_29 : a 29 = 115 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)

/-! ## a(898): Johnson's witness 140729946996736 = 2^23 · 16776317 -/

theorem sigma_two_pow_mul_prime (k : ℕ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    σ (2 ^ k * q) = (∑ i ∈ Finset.range (k + 1), 2 ^ i) * (q + 1) := by
  have hcop : Nat.Coprime (2 ^ k) q :=
    Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  rw [σ, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow Nat.prime_two,
    sigma_one_apply, hq.sum_divisors]

theorem sigma_898_witness : σ 140729946996736 % 140729946996736 = 898 := by
  have h := sigma_two_pow_mul_prime 23 (q := 16776317) (by norm_num) (by norm_num)
  have e : (2 : ℕ) ^ 23 * 16776317 = 140729946996736 := by norm_num
  have s : (∑ i ∈ Finset.range (23 + 1), (2 : ℕ) ^ i) * (16776317 + 1) = 281459893994370 := by
    simp [Finset.sum_range_succ]
  rw [e, s] at h
  rw [h]

theorem a_898_le : a 898 ≠ 0 ∧ a 898 ≤ 140729946996736 :=
  a_le_of (by norm_num) sigma_898_witness

/-! ## Main statements about n = 5 -/

/-- Parity split: a solution is m² or 2m², or an odd non-square. -/
theorem split : ∀ x, σ x % x = 5 → (∃ m, x = m ^ 2 ∨ x = 2 * m ^ 2) ∨ (Odd x ∧ ¬ IsSquare x) :=
  solution_split

/-- Unconditional shape of an odd non-square solution. -/
theorem odd_shape : ∀ x, Odd x → ¬ IsSquare x → σ x % x = 5 →
    Odd (σ x / x) ∧ 3 ≤ σ x / x ∧ 3 * x < σ x ∧ 8 ≤ x.primeFactors.card ∧ 111546435 ≤ x ∧
      ¬ IsPrimePow x ∧ (¬ 3 ∣ x → 33 ≤ x.primeFactors.card) :=
  odd_solution_structure

/-- Further constraints on an odd non-square solution (no bound on x): 5 ∤ x forces ω ≥ 16 and
x > 1.17·10^22; k ≥ 5 forces ω ≥ 54; k = 3 forces x ≡ 1 (mod 4) and the Euler-type form. -/
theorem odd_shape2 : ∀ x, Odd x → ¬ IsSquare x → σ x % x = 5 →
    (¬ 5 ∣ x → 16 ≤ x.primeFactors.card ∧ 11728838135940697098327 ≤ x) ∧
    (5 ≤ σ x / x → 54 ≤ x.primeFactors.card) ∧
    (σ x = 3 * x + 5 → x % 4 = 1 ∧ ∀ p e m, p.Prime → ¬ p ∣ m → Odd e → x = p ^ e * m ^ 2 →
      p % 4 = 1 ∧ e % 4 = 3) := by
  intro x hx hns h
  have hgt := (odd_solution_structure x hx hns h).2.2.1
  refine ⟨fun h5 => odd_three_abundant_not_five x hx h5 hgt.le,
    fun hk => (odd_five_abundant x hx ((Nat.mul_le_mul_right x hk).trans
      (Nat.div_mul_le_self (σ x) x))).1,
    fun h3 => ⟨(k3_mod_four x hx h3).1, fun p e m hp hpm he hxe =>
      k3_euler_form x p e m hx h3 hp hpm he hxe⟩⟩

/-- Reduction used by the computer search to 10^20 (search targets (E) and (O)). -/
theorem reduction : ∀ x, σ x % x = 5 → x ≤ 10 ^ 20 →
    ((∃ a u, Odd u ∧ x = 2 ^ a * u ^ 2 ∧ u ≤ Nat.sqrt (10 ^ 20)) ∧
      (∃ m, (x = m ^ 2 ∨ x = 2 * m ^ 2) ∧ m ≤ Nat.sqrt (10 ^ 20))) ∨
    (Odd x ∧ σ x = 3 * x + 5 ∧ 3 ∣ x ∧ 5 ∣ x ∧ 8 ≤ x.primeFactors.card ∧
      x.primeFactors.card ≤ 15 ∧ ∀ P, P.Prime → P ∣ x → P < 2 ^ 63) :=
  reduction_1e20

/-- If a(5) ≠ 0, the value a(5) is itself a solution, so `split`, `odd_shape`, `reduction` apply. -/
theorem a5_is_solution (h : a 5 ≠ 0) : σ (a 5) % a 5 = 5 := (a_spec 5 h).2

end A076495
