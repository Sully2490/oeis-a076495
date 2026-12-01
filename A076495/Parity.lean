import Mathlib

/-!
# A076495, r = 5: parity reductions (box, 2026-11-29)

σ = `ArithmeticFunction.sigma 1` (sum of divisors).
-/

open ArithmeticFunction

namespace A076495

/-- sum of divisors -/
abbrev σ (n : ℕ) : ℕ := sigma 1 n

lemma geom_mod_two {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    (∑ k ∈ Finset.range (e + 1), p ^ k) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ (e + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hp]
      simp
    rw [this]
    omega

lemma odd_base {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hodd : Odd (p ^ k)) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · subst h
    exfalso
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Nat.odd_iff, Nat.mul_mod_left] at hodd
    exact absurd hodd (by norm_num)
  · exact h

/-- odd n with odd σ(n) is a square -/
theorem square_of_odd_sigma (n : ℕ) : Odd n → Odd (σ n) → IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd hs
    have hp2 := odd_base hp hk hodd
    rw [σ, sigma_one_apply_prime_pow hp, Nat.odd_iff, geom_mod_two hp2 k] at hs
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    exact ⟨p ^ j, by ring⟩
  | zero =>
    intro h
    exact absurd h (by decide)
  | one =>
    intro _ _
    exact ⟨1, (one_mul 1).symm⟩
  | coprime a b ha hb hab iha ihb =>
    intro hodd hs
    have hoa : Odd a := (Nat.odd_mul.1 hodd).1
    have hob : Odd b := (Nat.odd_mul.1 hodd).2
    rw [σ, isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    obtain ⟨r, rfl⟩ := iha hoa hs.1
    obtain ⟨t, rfl⟩ := ihb hob hs.2
    exact ⟨r * t, by ring⟩

/-- σ(x) odd and x > 0 ⇒ x = m² or x = 2m². -/
theorem square_or_two_square_of_odd_sigma (x : ℕ) (hx : 0 < x) (hs : Odd (σ x)) :
    ∃ m, x = m ^ 2 ∨ x = 2 * m ^ 2 := by
  obtain ⟨a, n, hn, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := x) (by omega)
  have hcop : Nat.Coprime (2 ^ a) n := (Nat.coprime_two_left.2 hn).pow_left a
  rw [σ, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.odd_mul] at hs
  obtain ⟨k, hk⟩ := square_of_odd_sigma n hn hs.2
  rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨2 ^ b * k, Or.inl ?_⟩
    rw [hk, hb]; ring
  · refine ⟨2 ^ b * k, Or.inr ?_⟩
    rw [hk, hb]; ring

/-- σ(n²) is odd for odd n. -/
theorem odd_sigma_sq_of_odd (n : ℕ) : Odd n → Odd (σ (n ^ 2)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp2 := odd_base hp hk hodd
    rw [← pow_mul, σ, sigma_one_apply_prime_pow hp, Nat.odd_iff, geom_mod_two hp2]
    omega
  | zero => intro h; exact absurd h (by decide)
  | one => intro _; simp [σ]
  | coprime a b ha hb hab iha ihb =>
    intro hodd
    have hoa : Odd a := (Nat.odd_mul.1 hodd).1
    have hob : Odd b := (Nat.odd_mul.1 hodd).2
    rw [mul_pow, σ, isMultiplicative_sigma.map_mul_of_coprime (hab.pow 2 2), Nat.odd_mul]
    exact ⟨iha hoa, ihb hob⟩

/-- σ(2^c) is odd. -/
theorem odd_sigma_two_pow (c : ℕ) : Odd (σ (2 ^ c)) := by
  rw [σ, sigma_one_apply_prime_pow Nat.prime_two, Nat.odd_iff]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_succ]
    simp

/-- σ(2^c · u²) = σ(2^c) · σ(u²) for odd u, and σ(2^c) = 2^(c+1) - 1. -/
theorem sigma_two_pow_mul_odd_sq (c u : ℕ) (hu : Odd u) :
    σ (2 ^ c * u ^ 2) = (2 ^ (c + 1) - 1) * σ (u ^ 2) := by
  have hcop : Nat.Coprime (2 ^ c) (u ^ 2) :=
    ((Nat.coprime_two_left.2 hu).pow_left c).pow_right 2
  rw [σ, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow Nat.prime_two]
  congr 1
  have := Nat.geomSum_eq (le_refl 2) (c + 1)
  simpa using this

/-- (1) σ(x) is odd iff x is a square or twice a square (x > 0). -/
theorem odd_sigma_iff (x : ℕ) (hx : 0 < x) :
    Odd (σ x) ↔ ∃ m, x = m ^ 2 ∨ x = 2 * m ^ 2 := by
  constructor
  · exact square_or_two_square_of_odd_sigma x hx
  · rintro ⟨m, h | h⟩
    · have hm : m ≠ 0 := by rintro rfl; simp at h; omega
      obtain ⟨b, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
      have : x = 2 ^ (2 * b) * u ^ 2 := by rw [h]; ring
      rw [this, σ, isMultiplicative_sigma.map_mul_of_coprime
        (((Nat.coprime_two_left.2 hu).pow_left _).pow_right 2), Nat.odd_mul]
      exact ⟨odd_sigma_two_pow _, odd_sigma_sq_of_odd u hu⟩
    · have hm : m ≠ 0 := by rintro rfl; simp at h; omega
      obtain ⟨b, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
      have : x = 2 ^ (2 * b + 1) * u ^ 2 := by rw [h]; ring
      rw [this, σ, isMultiplicative_sigma.map_mul_of_coprime
        (((Nat.coprime_two_left.2 hu).pow_left _).pow_right 2), Nat.odd_mul]
      exact ⟨odd_sigma_two_pow _, odd_sigma_sq_of_odd u hu⟩

/-- A solution has x > 5 (the residue is < x). -/
theorem gt_five_of_sol (x : ℕ) (h : σ x % x = 5) : 5 < x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp at h
  · have := Nat.mod_lt (σ x) hx; omega

/-- (2) If σ(x) mod x = 5 and x is even, then σ(x) is odd, so x ∈ {m², 2m²}. -/
theorem even_solution_shape (x : ℕ) (he : Even x) (h : σ x % x = 5) :
    Odd (σ x) ∧ ∃ m, x = m ^ 2 ∨ x = 2 * m ^ 2 := by
  have hx : 0 < x := by have := gt_five_of_sol x h; omega
  have hodd : Odd (σ x) := by
    have hdm := Nat.div_add_mod (σ x) x
    rw [h] at hdm
    rw [← hdm]
    obtain ⟨r, hr⟩ := he
    exact ⟨r * (σ x / x) + 2, by rw [hr]; ring⟩
  exact ⟨hodd, square_or_two_square_of_odd_sigma x hx hodd⟩

/-- (2') If x is a square (any residue), σ(x) is odd and x ∈ {m², 2m²}. -/
theorem square_shape (x : ℕ) (hx : 0 < x) (hsq : IsSquare x) :
    Odd (σ x) ∧ ∃ m, x = m ^ 2 ∨ x = 2 * m ^ 2 := by
  obtain ⟨r, rfl⟩ := hsq
  have h : ∃ m, r * r = m ^ 2 ∨ r * r = 2 * m ^ 2 := ⟨r, Or.inl (by ring)⟩
  exact ⟨(odd_sigma_iff _ hx).2 h, h⟩

/-- Odd σ(x)/x for odd non-square solutions (σ(x) even). -/
theorem odd_nonsquare_sigma_even (x : ℕ) (hx : Odd x) (hns : ¬ IsSquare x) : Even (σ x) := by
  rcases Nat.even_or_odd (σ x) with h | h
  · exact h
  · exact absurd (square_of_odd_sigma x hx h) hns

theorem odd_nonsquare_k_odd (x : ℕ) (hx : Odd x) (hns : ¬ IsSquare x) (h : σ x % x = 5) :
    Odd (σ x / x) := by
  have hse := odd_nonsquare_sigma_even x hx hns
  have hdm := Nat.div_add_mod (σ x) x
  rw [h] at hdm
  rcases Nat.even_or_odd (σ x / x) with hq | hq
  · exfalso
    obtain ⟨r, hr⟩ := hq
    obtain ⟨t, ht⟩ := hse
    obtain ⟨y, rfl⟩ := hx
    rw [hr] at hdm
    have h1 : (2 * y + 1) * (r + r) + 5 = t + t := by rw [hdm, ht]
    have h2 : (2 * y + 1) * (r + r) = 2 * ((2 * y + 1) * r) := by ring
    omega
  · exact hq

/-- The three-way split: every solution lies in {m², 2m²} or is an odd non-square. -/
theorem solution_split (x : ℕ) (h : σ x % x = 5) :
    (∃ m, x = m ^ 2 ∨ x = 2 * m ^ 2) ∨ (Odd x ∧ ¬ IsSquare x) := by
  have hx : 0 < x := by have := gt_five_of_sol x h; omega
  rcases Nat.even_or_odd x with he | ho
  · exact Or.inl (even_solution_shape x he h).2
  · by_cases hsq : IsSquare x
    · exact Or.inl (square_shape x hx hsq).2
    · exact Or.inr ⟨ho, hsq⟩

/-- evensq representation: {m², 2m²} = {2^a u² : u odd} for positive x. -/
theorem sq_family_iff (x : ℕ) (hx : 0 < x) :
    (∃ m, x = m ^ 2 ∨ x = 2 * m ^ 2) ↔ ∃ a u, Odd u ∧ x = 2 ^ a * u ^ 2 := by
  constructor
  · rintro ⟨m, h | h⟩
    · have hm : m ≠ 0 := by rintro rfl; simp at h; omega
      obtain ⟨b, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
      exact ⟨2 * b, u, hu, by rw [h]; ring⟩
    · have hm : m ≠ 0 := by rintro rfl; simp at h; omega
      obtain ⟨b, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
      exact ⟨2 * b + 1, u, hu, by rw [h]; ring⟩
  · rintro ⟨a, u, hu, rfl⟩
    rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
    · exact ⟨2 ^ b * u, Or.inl (by ring)⟩
    · exact ⟨2 ^ b * u, Or.inr (by ring)⟩

/-- uniqueness of the representation 2^a u² (u odd). -/
theorem sq_family_unique (a b u v : ℕ) (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u ^ 2 = 2 ^ b * v ^ 2) : a = b ∧ u = v := by
  have key : ∀ a b u v : ℕ, Odd u → Odd v → a ≤ b → 2 ^ a * u ^ 2 = 2 ^ b * v ^ 2 → a = b := by
    intro a b u v hu hv hab h
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases Nat.eq_zero_or_pos c with hc | hc
    · omega
    · exfalso
      have : Even (u ^ 2) := by
        rw [h2]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hc
        exact ⟨2 ^ d * v ^ 2, by ring⟩
      exact (Nat.not_even_iff_odd.2 hu.pow) this
  have hab : a = b := by
    rcases le_total a b with hab | hab
    · exact key a b u v hu hv hab h
    · exact (key b a v u hv hu hab h.symm).symm
  subst hab
  refine ⟨rfl, ?_⟩
  have := Nat.eq_of_mul_eq_mul_left (by positivity) h
  exact Nat.pow_left_injective (by norm_num) this

end A076495
