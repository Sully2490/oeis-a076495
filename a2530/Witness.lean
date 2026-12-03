import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
Witness identities for the OEIS/SeqFan staging packs (staging-solvable).
These prove ONLY that the quoted number has the stated sigma value (an upper bound / witness).
They do NOT prove minimality; minimality rests on the exhaustive computer search + an independent check.
Toolchain used for the staging test: leanprover/lean4:v4.33.1, Mathlib rev 0df444a360eaa60ab8c11dca51a86af692955474.
-/

open ArithmeticFunction

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
local notation "σ" => sigma 1

theorem geom_two (k : ℕ) : (∑ i ∈ Finset.range (k + 1), (2:ℕ) ^ i) = 2 ^ (k + 1) - 1 := by
  have := Nat.geomSum_eq (m := 2) (le_refl 2) (k + 1)
  simpa using this

/-- σ(2^k * q) = (2^(k+1) - 1) * (q + 1) for an odd prime q. -/
theorem sigma_two_pow_mul_prime (k : ℕ) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    σ (2 ^ k * q) = (2 ^ (k + 1) - 1) * (q + 1) := by
  have hcop : Nat.Coprime (2 ^ k) q :=
    Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow Nat.prime_two,
    sigma_one_apply, hq.sum_divisors, geom_two]

/-- A076495: X = 2^33 * 17179866653 (17179866653 = 2^34 - 2531 prime) has σ(X) mod X = 2530. -/
theorem A076495_2530_witness :
    σ (2 ^ 33 * 17179866653) % (2 ^ 33 * 17179866653) = 2530 := by
  have hp : Nat.Prime 17179866653 := by norm_num
  rw [sigma_two_pow_mul_prime 33 hp (by norm_num)]
  norm_num

#print axioms A076495_2530_witness
