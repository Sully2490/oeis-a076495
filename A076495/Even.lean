import A076495.Pruning

/-! # evensq / evensig128 lemmas -/

open ArithmeticFunction Finset

namespace A076495

/-- Leftover factor is prime (PHASE2 §3): t > 1 with no prime factor ≤ L and t ≤ U < (L+1)². -/
theorem leftover_prime (t U L : ℕ) (ht : 1 < t) (htU : t ≤ U) (hUL : U < (L + 1) ^ 2)
    (hno : ∀ q, q.Prime → q ∣ t → L < q) : t.Prime := by
  by_contra hnp
  have hq : t.minFac.Prime := Nat.minFac_prime (by omega)
  have hLq : L + 1 ≤ t.minFac := hno _ hq (Nat.minFac_dvd t)
  have hsq : t.minFac ^ 2 ≤ t := by
    exact Nat.minFac_sq_le_self (by omega) hnp
  have : (L + 1) ^ 2 ≤ t.minFac ^ 2 := Nat.pow_le_pow_left hLq 2
  omega

/-- σ(q²) = q² + q + 1 for prime q (evensq line 63, evensig128 line 65). -/
theorem sigma_prime_sq (q : ℕ) (hq : q.Prime) : σ (q ^ 2) = q ^ 2 + q + 1 := by
  rw [σ, sigma_one_apply_prime_pow hq]; simp [Finset.sum_range_succ]; ring

/-- σ(p^(2a))·(p − 1) = p^(2a+1) − 1 (evensig128 `sig_p2a`), stated without subtraction. -/
theorem sigma_prime_pow_two_mul (p a : ℕ) (hp : p.Prime) :
    (p - 1) * σ (p ^ (2 * a)) + 1 = p ^ (2 * a + 1) := sigma_prime_pow_geom p (2 * a) hp

/-- σ(p^(2e)) for the running power sum in evensq (line 52): Σ_{j ≤ 2e} p^j. -/
theorem sigma_prime_pow_sum (p e : ℕ) (hp : p.Prime) :
    σ (p ^ (2 * e)) = ∑ j ∈ Finset.range (2 * e + 1), p ^ j := by
  rw [σ, sigma_one_apply_prime_pow hp]

/-- Range coverage: m² ≤ N ↔ m ≤ ⌊√N⌋, and 2^a·u² ≤ N ⇒ u ≤ ⌊√N⌋. -/
theorem sq_le_iff (m N : ℕ) : m ^ 2 ≤ N ↔ m ≤ Nat.sqrt N := by
  rw [Nat.le_sqrt']

theorem u_le_sqrt (a u N : ℕ) (h : 2 ^ a * u ^ 2 ≤ N) : u ≤ Nat.sqrt N := by
  rw [← sq_le_iff]
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h

/-- σ is the product of σ(p^e) over the prime factorization (the sieve's product, both programs). -/
theorem sigma_prod_factorization (n : ℕ) (hn : n ≠ 0) :
    σ n = ∏ p ∈ n.primeFactors, σ (p ^ n.factorization p) :=
  isMultiplicative_sigma.multiplicative_factorization _ hn

/-- oddk3 loop break (line 95): if m·p² > N then every x = m·p'^e·t·P^a with p ≤ p' < P, e, a ≥ 1,
t ≥ 1 exceeds N (all such x lie in the subtrees the break skips). -/
theorem loop_break_sound (N m p p' P e a t : ℕ) (hb : N < m * p * p) (hpp : p ≤ p') (hP : p' < P)
    (he : 1 ≤ e) (ha : 1 ≤ a) (ht : 1 ≤ t) : N < m * p' ^ e * t * P ^ a := by
  have h1 : p' ≤ p' ^ e := Nat.le_self_pow (by omega) p'
  have h2 : P ≤ P ^ a := Nat.le_self_pow (by omega) P
  have : m * p * p ≤ m * p' ^ e * t * P ^ a := by
    calc m * p * p ≤ m * p' * P := Nat.mul_le_mul (Nat.mul_le_mul_left m hpp) (by omega)
      _ ≤ m * p' ^ e * P ^ a := Nat.mul_le_mul (Nat.mul_le_mul_left m h1) h2
      _ ≤ m * p' ^ e * t * P ^ a := by
          apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_right _ ht
  omega

/-- oddk3 child loop (line 98): a child c = m·p^e is created only while c·p ≤ N; if c·p > N then
every candidate c·t·P^a with P > p, a ≥ 1, t ≥ 1 exceeds N. -/
theorem child_bound (N c p P a t : ℕ) (hb : N < c * p) (hP : p < P) (ha : 1 ≤ a) (ht : 1 ≤ t) :
    N < c * t * P ^ a := by
  have h2 : P ≤ P ^ a := Nat.le_self_pow (by omega) P
  have : c * p ≤ c * t * P ^ a := by
    calc c * p ≤ c * P := Nat.mul_le_mul_left c hP.le
      _ ≤ c * t * P ^ a := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ ht) h2
  omega

end A076495
