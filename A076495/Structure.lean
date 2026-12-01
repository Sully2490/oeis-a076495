import A076495.OddK3

/-!
# Unconditional structure of an odd non-square solution of σ(x) mod x = 5

No bound on x is assumed here (contrast `OddK3.lean`, which assumes x ≤ 10^20).
-/

open ArithmeticFunction Finset

namespace A076495

/-- `ConsecPrimes` from finite (kernel-decidable) checks, for any table `o`. -/
lemma consec_of_table (o : ℕ → ℕ) (p n0 : ℕ)
    (hmono : ∀ j < n0, ∀ i < j, o i < o j) (htwo : ∀ i < n0, 2 ≤ o i)
    (hcons : ∀ w < n0, ∀ q < o w, (primeB q && decide (p ≤ q)) = true → ∃ i < w, o i = q) :
    ConsecPrimes p n0 o where
  mono := fun i j hij hj => hmono j hj i hij
  two_le := fun i hi => htwo i hi
  cons := fun w hw q hq hpq hqw => hcons w hw q hqw (by simp [primeB_of_prime hq, hpq])

/-- the 33 consecutive primes 5, 7, …, 149 -/
def pr5 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]

def o5 (i : ℕ) : ℕ := pr5.getD i 0

theorem consec5_33 : ConsecPrimes 5 33 o5 :=
  consec_of_table o5 5 33 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the product ∏_{i<a} o_i/(o_i − 1) grows with a (every factor is ≥ 1) -/
lemma prod_g_mono {p n0 : ℕ} {o : ℕ → ℕ} (ho : ConsecPrimes p n0 o) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ n0) : ∏ i ∈ range a, g (o i) ≤ ∏ i ∈ range b, g (o i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [prod_range_add]
  have h0 : 0 ≤ ∏ i ∈ range a, g (o i) :=
    prod_nonneg (fun i hi => (g_pos (ho.two_le i (by simp at hi; omega))).le)
  have h1 : 1 ≤ ∏ i ∈ range d, g (o (a + i)) :=
    Finset.one_le_prod (fun i hi => one_le_g (ho.two_le _ (by simp at hi; omega)))
  nlinarith

/-- σ(x) < K·x whenever ∏_{q | x} q/(q − 1) ≤ K (x > 1). -/
lemma sigma_lt_of_f_le (K x : ℕ) (hx1 : 1 < x) (hf : f x.primeFactors ≤ K) : σ x < K * x := by
  have hxq : (0:ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have : (σ x : ℚ) < K * x :=
    calc (σ x : ℚ) < x * f x.primeFactors := sigma_lt_prod x hx1
      _ ≤ x * K := by gcongr
      _ = K * x := by ring
  exact_mod_cast this

/-- **Abundancy ⇒ many prime factors.** If every prime factor of x is ≥ p, the table `o` lists
the consecutive primes from p, and ∏_{i<J} o_i/(o_i − 1) ≤ K, then σ(x) ≥ K·x forces
ω(x) > J and x ≥ o_0 ⋯ o_J. -/
theorem omega_lower (K p n0 J : ℕ) (o : ℕ → ℕ) (ho : ConsecPrimes p n0 o) (hJ : J < n0)
    (hK : 2 ≤ K) (hprod : ∏ i ∈ range J, g (o i) ≤ K) (x : ℕ) (hx : 0 < x)
    (hfac : ∀ q ∈ x.primeFactors, q.Prime ∧ p ≤ q) (hab : K * x ≤ σ x) :
    J < x.primeFactors.card ∧ ∏ i ∈ range (J + 1), o i ≤ x := by
  have hx1 : 1 < x := by
    by_contra h1
    have : x = 1 := by omega
    subst this; simp [σ] at hab; omega
  have hcard : J < x.primeFactors.card := by
    by_contra hc; push Not at hc
    obtain ⟨_, hf⟩ := compare_consec p n0 o ho _ x.primeFactors rfl hfac (by omega)
    have := sigma_lt_of_f_le K x hx1 (hf.trans ((prod_g_mono ho hc (by omega)).trans hprod))
    omega
  refine ⟨hcard, ?_⟩
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := x.primeFactors) (n := J + 1) (by omega)
  obtain ⟨h1, _⟩ := compare_consec p n0 o ho (J + 1) S hSc (fun q hq => hfac q (hS hq)) (by omega)
  calc ∏ i ∈ range (J + 1), o i ≤ ∏ q ∈ S, q := h1
    _ ≤ ∏ q ∈ x.primeFactors, q :=
        prod_le_prod_of_subset_of_one_le' hS (fun q hq _ => (hfac q hq).1.one_lt.le)
    _ ≤ x := prod_primeFactors_le x hx

/-- Odd x with σ(x) ≥ 3x has ω(x) ≥ 8 and x ≥ 3·5·7·11·13·17·19·23 = 111546435
(∏_{p=3}^{19} p/(p−1) < 3, checked by `norm_num`). -/
theorem odd_three_abundant (x : ℕ) (hx : Odd x) (hab : 3 * x ≤ σ x) :
    8 ≤ x.primeFactors.card ∧ 111546435 ≤ x := by
  have h := omega_lower 3 3 16 7 (oS 0) consec3 (by norm_num) (by norm_num)
    (by simp [Finset.prod_range_succ, g, oS, oddPr]; norm_num) x hx.pos
    (fun q hq => have hq' := Nat.mem_primeFactors.1 hq; ⟨hq'.1, odd_prime_ge_three hx hq'.1 hq'.2.1⟩)
    hab
  have e : ∏ i ∈ range (7 + 1), oS 0 i = 111546435 := by decide +kernel
  omega

/-- Odd x with 3 ∤ x and σ(x) ≥ 3x has ω(x) ≥ 33 and x ≥ 5·7⋯149 (≈ 2.49·10^56). -/
theorem odd_three_abundant_not_three (x : ℕ) (hx : Odd x) (h3 : ¬ 3 ∣ x) (hab : 3 * x ≤ σ x) :
    33 ≤ x.primeFactors.card ∧
      248697058489879886676479289435973511424597310554477421735 ≤ x := by
  have hfac : ∀ q ∈ x.primeFactors, q.Prime ∧ 5 ≤ q := by
    intro q hq
    obtain ⟨hqp, hqx, _⟩ := Nat.mem_primeFactors.1 hq
    have h3q := odd_prime_ge_three hx hqp hqx
    refine ⟨hqp, ?_⟩
    rcases (show q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with rfl | rfl | h
    · exact absurd hqx h3
    · exact absurd hqp (by decide)
    · exact h
  have h := omega_lower 3 5 33 32 o5 consec5_33 (by norm_num) (by norm_num)
    (by simp [Finset.prod_range_succ, g, o5, pr5]; norm_num) x hx.pos hfac hab
  have e : ∏ i ∈ range (32 + 1), o5 i =
      248697058489879886676479289435973511424597310554477421735 := by decide +kernel
  omega

/-- the first 54 odd primes 3, 5, …, 257 -/
def pr3 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]

def o3 (i : ℕ) : ℕ := pr3.getD i 0

theorem consec3_54 : ConsecPrimes 3 54 o3 :=
  consec_of_table o3 3 54 (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma odd_factors (x : ℕ) (hx : Odd x) (q : ℕ) (hq : q ∈ x.primeFactors) : q.Prime ∧ 3 ≤ q :=
  have hq' := Nat.mem_primeFactors.1 hq; ⟨hq'.1, odd_prime_ge_three hx hq'.1 hq'.2.1⟩

/-- **Sharp for this method** (∏_{p ≤ 59, p ≠ 5} p/(p−1) ≈ 2.98997 < 3 < the same with 61):
odd x with 5 ∤ x and σ(x) ≥ 3x has ω(x) ≥ 16 and x ≥ 3·7·11⋯61 ≈ 1.17·10^22. -/
theorem odd_three_abundant_not_five (x : ℕ) (hx : Odd x) (h5 : ¬ 5 ∣ x) (hab : 3 * x ≤ σ x) :
    16 ≤ x.primeFactors.card ∧ 11728838135940697098327 ≤ x := by
  have hx1 : 1 < x := by
    by_contra h1; have : x = 1 := by omega
    subst this; simp [σ] at hab
  have h5T : ∀ S ⊆ x.primeFactors, 5 ∉ S := fun S hS h => h5 (Nat.dvd_of_mem_primeFactors (hS h))
  have hfac : ∀ S ⊆ x.primeFactors, ∀ q ∈ insert 5 S, q.Prime ∧ 3 ≤ q := by
    intro S hS q hq
    rcases mem_insert.1 hq with rfl | hq
    · exact ⟨by norm_num, by norm_num⟩
    · exact odd_factors x hx q (hS hq)
  have hcard : 16 ≤ x.primeFactors.card := by
    by_contra hc; push Not at hc
    obtain ⟨_, hf⟩ := compare_consec 3 54 o3 consec3_54 _ (insert 5 x.primeFactors)
      (card_insert_of_notMem (h5T _ subset_rfl)) (hfac _ subset_rfl) (by omega)
    have hP : ∏ i ∈ range 16, g (o3 i) ≤ 15 / 4 := by
      simp [Finset.prod_range_succ, g, o3, pr3]; norm_num
    have hmono := prod_g_mono consec3_54 (show x.primeFactors.card + 1 ≤ 16 by omega) (by omega)
    unfold f at hf
    rw [prod_insert (h5T _ subset_rfl)] at hf
    have hg5 : g 5 = 5 / 4 := by norm_num [g]
    have hfx : f x.primeFactors ≤ ((3 : ℕ) : ℚ) := by
      unfold f; push_cast; rw [hg5] at hf; linarith
    have := sigma_lt_of_f_le 3 x hx1 hfx
    omega
  refine ⟨hcard, ?_⟩
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := x.primeFactors) (n := 16) hcard
  obtain ⟨h1, _⟩ := compare_consec 3 54 o3 consec3_54 17 (insert 5 S)
    (by rw [card_insert_of_notMem (h5T S hS), hSc]) (hfac S hS) (by norm_num)
  rw [prod_insert (h5T S hS)] at h1
  have e : ∏ i ∈ range 17, o3 i = 5 * 11728838135940697098327 := by decide +kernel
  have hSx : ∏ q ∈ S, q ≤ x := (prod_le_prod_of_subset_of_one_le' hS
    (fun q hq _ => (odd_factors x hx q hq).1.one_lt.le)).trans (prod_primeFactors_le x hx.pos)
  omega

/-- **Large k, sharp for this method** (∏ over the first 53 odd primes ≈ 4.9824 ≤ 5 < the same
with 257): odd x with σ(x) ≥ 5x has ω(x) ≥ 54 and x ≥ 3·5⋯257 ≈ 8.26·10^102. -/
theorem odd_five_abundant (x : ℕ) (hx : Odd x) (hab : 5 * x ≤ σ x) :
    54 ≤ x.primeFactors.card ∧ (∏ i ∈ range 54, o3 i) ≤ x := by
  have h := omega_lower 5 3 54 53 o3 consec3_54 (by norm_num) (by norm_num)
    (by simp [Finset.prod_range_succ, g, o3, pr3]; norm_num) x hx.pos (odd_factors x hx) hab
  exact ⟨h.1, h.2⟩

/-- **Unconditional shape of an odd non-square solution.** If x is odd, not a square, and
σ(x) mod x = 5, then k = σ(x) div x is odd and ≥ 3 (so σ(x) > 3x), ω(x) ≥ 8, x ≥ 111546435,
x is not a prime power, and if 3 ∤ x then ω(x) ≥ 33. -/
theorem odd_solution_structure (x : ℕ) (hx : Odd x) (hns : ¬ IsSquare x) (h : σ x % x = 5) :
    Odd (σ x / x) ∧ 3 ≤ σ x / x ∧ 3 * x < σ x ∧ 8 ≤ x.primeFactors.card ∧ 111546435 ≤ x ∧
      ¬ IsPrimePow x ∧ (¬ 3 ∣ x → 33 ≤ x.primeFactors.card) := by
  have h5 := gt_five_of_sol x h
  have hk := odd_nonsquare_k_odd x hx hns h
  have hdm := Nat.div_add_mod (σ x) x
  rw [h] at hdm
  have hk1 : σ x / x ≠ 1 := by
    intro h1
    exact sigma_ne_add_five x hx hns h5 (by rw [h1] at hdm; omega)
  have hk3 : 3 ≤ σ x / x := by
    rcases hk with ⟨j, hj⟩; omega
  have hgt : 3 * x < σ x := by
    have : 3 * x ≤ x * (σ x / x) := by rw [mul_comm x]; exact Nat.mul_le_mul_right x hk3
    omega
  obtain ⟨h8, hlb⟩ := odd_three_abundant x hx hgt.le
  refine ⟨hk, hk3, hgt, h8, hlb, ?_, fun h3 => (odd_three_abundant_not_three x hx h3 hgt.le).1⟩
  rintro ⟨q, e, hq, he, rfl⟩
  rw [Nat.primeFactors_prime_pow he.ne' (Nat.prime_iff.2 hq)] at h8
  simp at h8

/-! ## Mod 4 constraint -/

lemma geom_mod_four_three {p : ℕ} (hp : p % 4 = 3) (j : ℕ) :
    (∑ i ∈ range (2 * j + 2), p ^ i) % 4 = 0 := by
  induction j with
  | zero => simp [Finset.sum_range_succ]; omega
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      show 2 * j + 2 + 1 = 2 * j + 3 by ring]
    have e : p ^ (2 * j + 2) + p ^ (2 * j + 3) = p ^ (2 * j + 2) * (1 + p) := by ring
    have : p ^ (2 * j + 2) * (1 + p) % 4 = 0 := by
      rw [Nat.mul_mod, show (1 + p) % 4 = 0 by omega]; simp
    omega

lemma pow_mod_four_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) : p ^ e % 4 = 1 := by
  rw [Nat.pow_mod, hp]; simp

/-- For odd n: if 4 ∤ σ(n) then n ≡ 1 (mod 4). (A prime p ≡ 3 (mod 4) to an odd power
contributes 1 + p + ⋯ + p^e ≡ 0 (mod 4); all other odd prime powers are ≡ 1 (mod 4).) -/
theorem odd_sigma_mod_four (n : ℕ) : Odd n → σ n % 4 ≠ 0 → n % 4 = 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd hs
    have hp2 := odd_base hp hk hodd
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
    · exact pow_mod_four_one h1 k
    · rw [σ, sigma_one_apply_prime_pow hp] at hs
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [← two_mul, pow_mul]
        exact pow_mod_four_one (by simp [Nat.pow_mod, h3]) j
      · exact absurd (show 2 * j + 1 + 1 = 2 * j + 2 by ring ▸ geom_mod_four_three h3 j) hs
  | zero => intro h; exact absurd h (by decide)
  | one => intro _ _; rfl
  | coprime a b ha hb hab iha ihb =>
    intro hodd hs
    rw [σ, isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    have h1 : σ a % 4 ≠ 0 := fun h => hs (by rw [Nat.mul_mod, show sigma 1 a % 4 = 0 from h]; simp)
    have h2 : σ b % 4 ≠ 0 := fun h => hs (by rw [Nat.mul_mod, show sigma 1 b % 4 = 0 from h]; simp)
    rw [Nat.mul_mod, iha (Nat.odd_mul.1 hodd).1 h1, ihb (Nat.odd_mul.1 hodd).2 h2]

/-- If x is odd, σ(x) = kx + 5 and k ≡ 3 (mod 4), then x ≡ 1 (mod 4). -/
theorem odd_solution_mod_four (x k : ℕ) (hx : Odd x) (h : σ x = k * x + 5) (hk : k % 4 = 3) :
    x % 4 = 1 := by
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by rcases hx with ⟨y, rfl⟩; omega
  rcases hx4 with h1 | h3
  · exact h1
  · apply odd_sigma_mod_four x hx
    rw [h, Nat.add_mod, Nat.mul_mod, hk, h3]; norm_num

/-- **k = 3 case.** Odd x with σ(x) = 3x + 5 has x ≡ 1 (mod 4) and σ(x) ≡ 0 (mod 4). -/
theorem k3_mod_four (x : ℕ) (hx : Odd x) (h : σ x = 3 * x + 5) : x % 4 = 1 ∧ σ x % 4 = 0 := by
  have := odd_solution_mod_four x 3 hx h (by norm_num)
  omega

lemma geom_mod_four_one {p : ℕ} (hp : p % 4 = 1) (n : ℕ) : (∑ i ∈ range n, p ^ i) % 4 = n % 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.add_mod, ih, pow_mod_four_one hp]; omega

/-- **Euler-type form.** Let x ≡ 1 (mod 4) be odd with 4 | σ(x). If x = p^e·m² with p prime,
p ∤ m and e odd (i.e. p is the only prime to an odd power), then p ≡ 1 (mod 4) and e ≡ 3 (mod 4). -/
theorem euler_form_mod_four (x p e m : ℕ) (hx : Odd x) (hx4 : x % 4 = 1) (hs : 4 ∣ σ x)
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : Odd e) (hxe : x = p ^ e * m ^ 2) :
    p % 4 = 1 ∧ e % 4 = 3 := by
  subst hxe
  have hm : Odd m := by
    have h2 : Odd (m * m) := by simpa [sq] using (Nat.odd_mul.1 hx).2
    exact (Nat.odd_mul.1 h2).1
  have hp2 := odd_base hp he.pos (Nat.odd_mul.1 hx).1
  have hm2 : m ^ 2 % 4 = 1 := by
    obtain ⟨t, rfl⟩ := hm
    rw [show (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 by ring]; omega
  have hcop : Nat.Coprime (p ^ e) (m ^ 2) :=
    Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  rw [σ, isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  have h4 : 4 ∣ sigma 1 (p ^ e) := by
    have hc : Nat.Coprime 4 (σ (m ^ 2)) := by
      simpa using (Nat.coprime_two_left.2 (odd_sigma_sq_of_odd m hm)).pow_left 2
    exact hc.dvd_of_dvd_mul_right hs
  have hpe : p ^ e % 4 = 1 := by
    rw [Nat.mul_mod, hm2] at hx4; simpa using hx4
  have hp1 : p % 4 = 1 := by
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
    · exact h
    · exfalso
      obtain ⟨j, rfl⟩ := he
      have h2 : (p ^ 2) ^ j % 4 = 1 := pow_mod_four_one (by simp [Nat.pow_mod, h]) j
      rw [pow_succ, pow_mul, Nat.mul_mod, h2, h] at hpe
      norm_num at hpe
  have hg := geom_mod_four_one hp1 (e + 1)
  rw [sigma_one_apply_prime_pow hp] at h4
  exact ⟨hp1, by omega⟩

/-- **k = 3 case.** If σ(x) = 3x + 5 (x odd) and p is the only prime dividing x to an odd power,
x = p^e·m², then p ≡ 1 (mod 4) and e ≡ 3 (mod 4). -/
theorem k3_euler_form (x p e m : ℕ) (hx : Odd x) (h : σ x = 3 * x + 5) (hp : p.Prime)
    (hpm : ¬ p ∣ m) (he : Odd e) (hxe : x = p ^ e * m ^ 2) : p % 4 = 1 ∧ e % 4 = 3 :=
  euler_form_mod_four x p e m hx (k3_mod_four x hx h).1
    (Nat.dvd_of_mod_eq_zero (k3_mod_four x hx h).2) hp hpm he hxe

end A076495
