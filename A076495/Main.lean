import A076495.Even

/-! # Bundled reduction for A076495 a(5), N = 10^20 -/

open ArithmeticFunction

namespace A076495

/-- **Exhaustiveness of the parity split at N = 10^20.** Every x ≤ 10^20 with σ(x) mod x = 5 is
(E) of the form 2^a·u² with u odd, u ≤ ⌊√(10^20)⌋, equivalently m² or 2m² with m ≤ ⌊√(10^20)⌋
(the evensq / evensig128 search sets), or
(O) odd with σ(x) = 3x + 5, 3 | x, 5 | x, 8 ≤ ω(x) ≤ 15, every prime factor < 2^63
(the oddk3 / oddprim128 target). -/
theorem reduction_1e20 (x : ℕ) (h : σ x % x = 5) (hN : x ≤ 10 ^ 20) :
    ((∃ a u, Odd u ∧ x = 2 ^ a * u ^ 2 ∧ u ≤ Nat.sqrt (10 ^ 20)) ∧
      (∃ m, (x = m ^ 2 ∨ x = 2 * m ^ 2) ∧ m ≤ Nat.sqrt (10 ^ 20))) ∨
    (Odd x ∧ σ x = 3 * x + 5 ∧ 3 ∣ x ∧ 5 ∣ x ∧ 8 ≤ x.primeFactors.card ∧
      x.primeFactors.card ≤ 15 ∧ ∀ P, P.Prime → P ∣ x → P < 2 ^ 63) := by
  have hx0 : 0 < x := by have := gt_five_of_sol x h; omega
  rcases solution_split x h with hE | ⟨ho, hns⟩
  · left
    obtain ⟨a, u, hu, hxu⟩ := (sq_family_iff x hx0).1 hE
    refine ⟨⟨a, u, hu, hxu, u_le_sqrt a u _ (hxu ▸ hN)⟩, ?_⟩
    obtain ⟨m, hm⟩ := hE
    refine ⟨m, hm, ?_⟩
    rw [← sq_le_iff]
    rcases hm with hm | hm <;> omega
  · right
    exact ⟨ho, odd_branch x ho hns h hN⟩

end A076495
