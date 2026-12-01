import A076495.Abundancy

/-!
# Odd non-square branch: k = 3 for x ≤ 10^20; forced 3 | x, 5 | x; 8 ≤ ω(x) ≤ 15; P < 2^63.
-/

open ArithmeticFunction Finset

namespace A076495

/-- the first 16 odd primes -/
def oddPr : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

/-- consecutive primes from `oddPr[s]` -/
def oS (s i : ℕ) : ℕ := oddPr.getD (i + s) 0

/-- trial-division primality as a Bool (used only to make the finite table check decidable) -/
def primeB (q : ℕ) : Bool := (List.range q).all (fun d => decide (d < 2 ∨ q % d ≠ 0))

lemma primeB_of_prime {q : ℕ} (hq : q.Prime) : primeB q = true := by
  unfold primeB
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range] at hd
  simp only [decide_eq_true_eq]
  by_contra h
  push Not at h
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero h.2
  rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | h1 <;> omega

lemma consec_of_dec (s p n0 : ℕ)
    (hmono : ∀ j < n0, ∀ i < j, oS s i < oS s j)
    (htwo : ∀ i < n0, 2 ≤ oS s i)
    (hcons : ∀ w < n0, ∀ q < oS s w, (primeB q && decide (p ≤ q)) = true →
      ∃ i < w, oS s i = q) :
    ConsecPrimes p n0 (oS s) where
  mono := fun i j hij hj => hmono j hj i hij
  two_le := fun i hi => htwo i hi
  cons := fun w hw q hq hpq hqw =>
    hcons w hw q hqw (by simp [primeB_of_prime hq, hpq])

theorem consec3 : ConsecPrimes 3 16 (oS 0) := consec_of_dec 0 3 16 (by decide) (by decide) (by decide)
theorem consec5 : ConsecPrimes 5 15 (oS 1) := consec_of_dec 1 5 15 (by decide) (by decide) (by decide)
theorem consec7 : ConsecPrimes 7 14 (oS 2) := consec_of_dec 2 7 14 (by decide) (by decide) (by decide)

lemma odd_prime_ge_three {x q : ℕ} (hx : Odd x) (hq : q.Prime) (hqx : q ∣ x) : 3 ≤ q := by
  have h2 := hq.two_le
  by_contra h
  have : q = 2 := by omega
  subst this
  exact (Nat.not_even_iff_odd.2 hx) (even_iff_two_dvd.2 hqx)

lemma sigma_ge_self (x : ℕ) (hx : 0 < x) : x ≤ σ x := by
  rw [σ, sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self x (by omega))

/-- Odd x ≤ 10^20 has σ(x) < 4x (Lemma B with the 15 odd primes 3..53; 3⋯59 > 10^20). -/
theorem odd_sigma_lt_four (x : ℕ) (hx : Odd x) (hN : x ≤ 10 ^ 20) : σ x < 4 * x := by
  rcases Nat.lt_or_ge 1 x with h1 | h1
  · have := lowcut_sound 4 (10 ^ 20) 1 x 3 16 15 (oS 0) consec3 (by norm_num)
      (by decide) (by norm_num) h1
      (fun q hq hq1 => absurd (Nat.le_of_dvd one_pos hq1) (by have := hq.two_le; omega))
      (fun q hq hqx => odd_prime_ge_three hx hq hqx) (by simpa using hN) (by decide)
    simpa using this
  · have : x = 1 := by rcases hx with ⟨k, hk⟩; omega
    subst this; simp [σ]

/-- ω(x) ≤ 15 for odd 0 < x ≤ 10^20. -/
theorem odd_omega_le_15 (x : ℕ) (hx : Odd x) (hN : x ≤ 10 ^ 20) : x.primeFactors.card ≤ 15 := by
  have hx0 : 0 < x := hx.pos
  have hT : ∀ q ∈ x.primeFactors, q.Prime ∧ 3 ≤ q := by
    intro q hq
    have hq' := Nat.mem_primeFactors.1 hq
    exact ⟨hq'.1, odd_prime_ge_three hx hq'.1 hq'.2.1⟩
  exact (card_and_f_bound 3 16 15 (10 ^ 20) (oS 0) consec3 (by norm_num) (by decide)
    x.primeFactors hT ((prod_primeFactors_le x hx0).trans hN)).1


lemma sigma_prime (p : ℕ) (hp : p.Prime) : σ p = p + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ] at h
  rw [σ, h]; ring

/-- k = 1 is impossible: an odd non-square x > 5 has σ(x) ≠ x + 5. -/
theorem sigma_ne_add_five (x : ℕ) (hx : Odd x) (hns : ¬ IsSquare x) (h5 : 5 < x) :
    σ x ≠ x + 5 := by
  intro heq
  by_cases hp : x.Prime
  · have := sigma_prime x hp
    omega
  · set q := x.minFac with hq
    have hx1 : x ≠ 1 := by omega
    have hqp : q.Prime := Nat.minFac_prime hx1
    have hqx : q ∣ x := Nat.minFac_dvd x
    have hq3 : 3 ≤ q := odd_prime_ge_three hx hqp hqx
    obtain ⟨c, hc⟩ := hqx
    have hqlt : q < x := by
      rcases Nat.lt_or_ge q x with h | h
      · exact h
      · exfalso; have : q = x := le_antisymm (Nat.minFac_le (by omega)) h
        exact hp (this ▸ hqp)
    have hc1 : 1 < c := by
      rcases Nat.lt_or_ge 1 c with h | h
      · exact h
      · interval_cases c <;> omega
    have hcq : q ≤ c := by
      have := Nat.minFac_le_of_dvd hc1 (Dvd.intro_left q hc.symm)
      rwa [← hq] at this
    have hcne : c ≠ q := by
      intro h; apply hns; exact ⟨q, by rw [hc, h]⟩
    have hcx : c < x := by
      rw [hc]; nlinarith
    have hsub : ({1, q, c, x} : Finset ℕ) ⊆ x.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rcases hd with h | h | h | h <;> rw [h]
      · exact one_dvd _
      · exact ⟨c, hc⟩
      · exact Dvd.intro_left q hc.symm
    have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hle
    have : σ x = ∑ d ∈ x.divisors, d := by rw [σ, sigma_one_apply]
    omega

/-- (3) **k = 3**: an odd non-square x ≤ 10^20 with σ(x) mod x = 5 has σ(x) = 3x + 5. -/
theorem odd_nonsquare_solution_k3 (x : ℕ) (hx : Odd x) (hns : ¬ IsSquare x)
    (h : σ x % x = 5) (hN : x ≤ 10 ^ 20) : σ x = 3 * x + 5 := by
  have h5 := gt_five_of_sol x h
  have hk := odd_nonsquare_k_odd x hx hns h
  have hdm := Nat.div_add_mod (σ x) x
  rw [h] at hdm
  set k := σ x / x with hkdef
  clear_value k
  have h4 := odd_sigma_lt_four x hx hN
  have hge := sigma_ge_self x (by omega)
  have hk4 : k < 4 := by
    by_contra hk4; push Not at hk4
    have : x * 4 ≤ x * k := Nat.mul_le_mul_left x hk4
    linarith
  have hk0 : k ≠ 0 := by rintro hk0; rw [hk0] at hdm; omega
  have hk1 : k ≠ 1 := by
    rintro hk1; rw [hk1] at hdm
    exact sigma_ne_add_five x hx hns h5 (by omega)
  have hk2 : k ≠ 2 := by rintro hk2; rw [hk2] at hk; exact (Nat.not_even_iff_odd.2 hk) (by decide)
  have : k = 3 := by omega
  rw [this] at hdm; omega

/-- converse bookkeeping: odd x with σ(x) = 3x + 5 is a non-square with σ(x) mod x = 5. -/
theorem k3_target_is_solution (x : ℕ) (hx : Odd x) (h : σ x = 3 * x + 5) :
    ¬ IsSquare x ∧ σ x % x = 5 ∧ 5 < x := by
  have h5 : 5 < x := by
    by_contra hle; push Not at hle
    rcases hx with ⟨y, rfl⟩
    have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp [σ] at h
    · rw [show 2 * 1 + 1 = 3 by rfl, sigma_prime 3 Nat.prime_three] at h; omega
    · rw [show 2 * 2 + 1 = 5 by rfl, sigma_prime 5 (by norm_num)] at h; omega
  refine ⟨?_, ?_, h5⟩
  · intro hsq
    have := (square_shape x hx.pos hsq).1
    rw [h] at this
    rcases hx with ⟨y, rfl⟩
    rcases this with ⟨z, hz⟩
    omega
  · rw [h, show 3 * x + 5 = 5 + x * 3 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5]

/-- (4a) 3 | x for odd x ≤ 10^20 with σ(x) = 3x + 5. -/
theorem forced_three (x : ℕ) (hx : Odd x) (h : σ x = 3 * x + 5) (hN : x ≤ 10 ^ 20) : 3 ∣ x := by
  obtain ⟨_, _, h5⟩ := k3_target_is_solution x hx h
  by_contra h3
  have := lowcut_sound 3 (10 ^ 20) 1 x 5 15 14 (oS 1) consec5 (by norm_num)
    (by decide) (by norm_num) (by omega)
    (fun q hq hq1 => absurd (Nat.le_of_dvd one_pos hq1) (by have := hq.two_le; omega))
    (fun q hq hqx => by
      have := odd_prime_ge_three hx hq hqx
      have : q ≠ 3 := by rintro rfl; exact h3 hqx
      have : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
      omega)
    (by simpa using hN) (by decide)
  simp at this; omega

lemma two_sigma_three_pow (a : ℕ) : 2 * σ (3 ^ a) + 1 = 3 ^ (a + 1) := by
  rw [σ, sigma_one_apply_prime_pow Nat.prime_three]
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]; ring

/-- (4b) 5 | x for odd x ≤ 10^20 with σ(x) = 3x + 5. -/
theorem forced_five (x : ℕ) (hx : Odd x) (h : σ x = 3 * x + 5) (hN : x ≤ 10 ^ 20) : 5 ∣ x := by
  obtain ⟨_, _, h5⟩ := k3_target_is_solution x hx h
  have h3 := forced_three x hx h hN
  by_contra h5d
  obtain ⟨a, y, hy3, hxy⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := x) (by omega) 3 (by norm_num)
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp at hxy; exact absurd (hxy ▸ h3) hy3
    · exact ha
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hxy; omega)
  have hyodd : Odd y := (Nat.odd_mul.1 (hxy ▸ hx)).2
  have h2s := two_sigma_three_pow a
  rcases Nat.lt_or_ge 1 y with hy1 | hy1
  · have hpa : 3 ≤ 3 ^ a := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hB : 10 ^ 20 / 3 ^ a < ∏ i ∈ range (13 + 1), oS 2 i := by
      calc 10 ^ 20 / 3 ^ a ≤ 10 ^ 20 / 3 := Nat.div_le_div_left hpa (by norm_num)
        _ < _ := by decide
    have hPP : ∏ i ∈ range 13, oS 2 i ≤ 2 * ∏ i ∈ range 13, (oS 2 i - 1) := by decide
    have hcut : σ (3 ^ a) * ∏ i ∈ range 13, oS 2 i ≤ 3 * 3 ^ a * ∏ i ∈ range 13, (oS 2 i - 1) := by
      calc σ (3 ^ a) * ∏ i ∈ range 13, oS 2 i ≤ σ (3 ^ a) * (2 * ∏ i ∈ range 13, (oS 2 i - 1)) :=
            Nat.mul_le_mul_left _ hPP
        _ = (2 * σ (3 ^ a)) * ∏ i ∈ range 13, (oS 2 i - 1) := by ring
        _ ≤ 3 ^ (a + 1) * ∏ i ∈ range 13, (oS 2 i - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * 3 ^ a * ∏ i ∈ range 13, (oS 2 i - 1) := by ring
    have := lowcut_sound 3 (10 ^ 20) (3 ^ a) y 7 14 13 (oS 2) consec7 (by norm_num) hB
      (by positivity) hy1
      (fun q hq hqn => by
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow hqn)
        omega)
      (fun q hq hqy => by
        have := odd_prime_ge_three hyodd hq hqy
        have : q ≠ 3 := by rintro rfl; exact hy3 hqy
        have : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
        have : q ≠ 5 := by rintro rfl; exact h5d (hxy ▸ Dvd.dvd.mul_left hqy _)
        have : q ≠ 6 := by rintro rfl; exact absurd hq (by decide)
        omega)
      (hxy ▸ hN) hcut
    rw [← hxy] at this; omega
  · have hy : y = 1 := by omega
    subst hy
    simp at hxy
    rw [hxy] at h
    have : 3 * 3 ^ a = 3 ^ (a + 1) := by ring
    omega

/-- (4c) ω(x) ≥ 8 for odd x with σ(x) = 3x + 5 (∏_{p=3}^{19} p/(p-1) < 3). -/
theorem omega_ge_8 (x : ℕ) (hx : Odd x) (h : σ x = 3 * x + 5) : 8 ≤ x.primeFactors.card := by
  obtain ⟨_, _, h5⟩ := k3_target_is_solution x hx h
  by_contra hc; push Not at hc
  have hT : ∀ q ∈ x.primeFactors, q.Prime ∧ 3 ≤ q := by
    intro q hq
    have hq' := Nat.mem_primeFactors.1 hq
    exact ⟨hq'.1, odd_prime_ge_three hx hq'.1 hq'.2.1⟩
  obtain ⟨_, hf⟩ := compare_consec 3 16 (oS 0) consec3 _ x.primeFactors rfl hT (by omega)
  have hmono : ∏ i ∈ range x.primeFactors.card, g (oS 0 i) ≤ ∏ i ∈ range 7, g (oS 0 i) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show x.primeFactors.card ≤ 7 by omega)
    rw [hd, prod_range_add]
    have h0 : 0 ≤ ∏ i ∈ range x.primeFactors.card, g (oS 0 i) :=
      prod_nonneg (fun i hi => (g_pos (consec3.two_le i (by simp at hi; omega))).le)
    have h1 : 1 ≤ ∏ i ∈ range d, g (oS 0 (x.primeFactors.card + i)) :=
      Finset.one_le_prod (fun i hi => one_le_g (consec3.two_le _ (by simp at hi; omega)))
    nlinarith
  have h7 : ∏ i ∈ range 7, g (oS 0 i) < 3 := by
    simp [Finset.prod_range_succ, g, oS, oddPr]; norm_num
  have hs := sigma_lt_prod x (by omega)
  have hxq : (0:ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have : (σ x : ℚ) < 3 * x := by
    calc (σ x : ℚ) < x * f x.primeFactors := hs
      _ ≤ x * 3 := by gcongr; linarith
      _ = 3 * x := by ring
  have : σ x < 3 * x := by exact_mod_cast this
  omega

/-- (4d) every prime P | x satisfies P < 2^63 (and 15·P | x when P ∉ {3, 5}). -/
theorem prime_factor_lt (x : ℕ) (hx : Odd x) (h : σ x = 3 * x + 5) (hN : x ≤ 10 ^ 20)
    (P : ℕ) (hP : P.Prime) (hPx : P ∣ x) : (P ≠ 3 → P ≠ 5 → 15 * P ∣ x) ∧ P < 2 ^ 63 := by
  have h3 := forced_three x hx h hN
  have h5 := forced_five x hx h hN
  have h15 : 15 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5
  have hx0 : 0 < x := hx.pos
  have part : P ≠ 3 → P ≠ 5 → 15 * P ∣ x := by
    intro h3' h5'
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ h15 hPx
    rw [show (15:ℕ) = 3 * 5 by norm_num]
    apply Nat.Coprime.mul_left
    · exact (Nat.coprime_primes Nat.prime_three hP).2 (Ne.symm h3')
    · exact (Nat.coprime_primes (by norm_num) hP).2 (Ne.symm h5')
  refine ⟨part, ?_⟩
  by_cases h3' : P = 3
  · subst h3'; norm_num
  by_cases h5' : P = 5
  · subst h5'; norm_num
  have := Nat.le_of_dvd hx0 (part h3' h5')
  omega

/-- Bundled statement of the odd branch for N = 10^20. -/
theorem odd_branch (x : ℕ) (hx : Odd x) (hns : ¬ IsSquare x) (h : σ x % x = 5)
    (hN : x ≤ 10 ^ 20) :
    σ x = 3 * x + 5 ∧ 3 ∣ x ∧ 5 ∣ x ∧ 8 ≤ x.primeFactors.card ∧ x.primeFactors.card ≤ 15 ∧
      ∀ P, P.Prime → P ∣ x → P < 2 ^ 63 := by
  have hk := odd_nonsquare_solution_k3 x hx hns h hN
  exact ⟨hk, forced_three x hx hk hN, forced_five x hx hk hN, omega_ge_8 x hx hk,
    odd_omega_le_15 x hx hN, fun P hP hPx => (prime_factor_lt x hx hk hN P hP hPx).2⟩

end A076495
