import A076495.OddK3

/-!
# oddk3 / oddprim128 tree lemmas: decomposition, Lemma U, upper cut, exact P formulas,
small-s branch, coprime-extension prune (b′), Lemma M and its corrected corollary,
primitive non-deficient divisors and the oddprim128 leaf range.
-/

open ArithmeticFunction Finset

namespace A076495

lemma coprime_pow_of_not_dvd {P m : ℕ} (hP : P.Prime) (hPm : ¬ P ∣ m) (a : ℕ) :
    Nat.Coprime m (P ^ a) :=
  Nat.Coprime.pow_right a (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hP).2 hPm))

lemma sigma_mul_prime_pow {P m : ℕ} (hP : P.Prime) (hPm : ¬ P ∣ m) (a : ℕ) :
    σ (m * P ^ a) = σ m * σ (P ^ a) := by
  rw [σ, isMultiplicative_sigma.map_mul_of_coprime (coprime_pow_of_not_dvd hP hPm a)]

lemma sigma_prime_pow_succ (P b : ℕ) (hP : P.Prime) : σ (P ^ (b + 1)) = P ^ (b + 1) + σ (P ^ b) := by
  rw [σ, σ, sigma_one_apply_prime_pow hP, sigma_one_apply_prime_pow hP, Finset.sum_range_succ]
  ring

/-- (P-1)·σ(P^b) + 1 = P^(b+1) -/
lemma sigma_prime_pow_geom (P b : ℕ) (hP : P.Prime) : (P - 1) * σ (P ^ b) + 1 = P ^ (b + 1) := by
  rw [σ, sigma_one_apply_prime_pow hP]
  have h1 : 1 ≤ P := hP.one_lt.le
  induction b with
  | zero => simp; omega
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
    simp only [Nat.add_sub_cancel_left]
    ring

/-- Tree decomposition: every x > 1 is m·P^a with P its largest prime, a ≥ 1, P ∤ m,
and every prime of m is < P. -/
theorem tree_decomp (x : ℕ) (hx : 1 < x) :
    ∃ m P a, P.Prime ∧ 1 ≤ a ∧ x = m * P ^ a ∧ ¬ P ∣ m ∧ (∀ q, q.Prime → q ∣ m → q < P) ∧
      (∀ q, q.Prime → q ∣ x → q ≤ P) := by
  have hne : x.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hx
  set P := x.primeFactors.max' hne
  have hPmem : P ∈ x.primeFactors := max'_mem _ hne
  have hP : P.Prime := (Nat.mem_primeFactors.1 hPmem).1
  have hPx : P ∣ x := (Nat.mem_primeFactors.1 hPmem).2.1
  have hmax : ∀ q, q.Prime → q ∣ x → q ≤ P := fun q hq hqx =>
    le_max' _ q (Nat.mem_primeFactors.2 ⟨hq, hqx, by omega⟩)
  obtain ⟨a, m, hPm, hxm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := x) (by omega) P hP.ne_one
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hxm; exact absurd (hxm ▸ hPx) hPm
    · exact h
  refine ⟨m, P, a, hP, ha, by rw [hxm, mul_comm], hPm, ?_, hmax⟩
  intro q hq hqm
  have hle := hmax q hq (hxm ▸ Dvd.dvd.mul_left hqm _)
  rcases Nat.lt_or_ge q P with h | h
  · exact h
  · exfalso; have : q = P := le_antisymm hle h
    exact hPm (this ▸ hqm)

/-- **Lemma U**: if σ(m'P^a) = k·m'P^a + r (P prime, P ∤ m', a ≥ 1) and σ(m') > r, then σ(m') < k·m'. -/
theorem lemmaU (k r m P a : ℕ) (hP : P.Prime) (hPm : ¬ P ∣ m) (ha : 1 ≤ a)
    (h : σ (m * P ^ a) = k * (m * P ^ a) + r) (hs : r < σ m) : σ m < k * m := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [sigma_mul_prime_pow hP hPm, sigma_prime_pow_succ P b hP] at h
  have h1 : 1 ≤ σ (P ^ b) := sigma_pos _ (pow_pos hP.pos _)
  by_contra hc; push Not at hc
  have : k * m * P ^ (b + 1) ≤ σ m * P ^ (b + 1) := Nat.mul_le_mul_right _ hc
  have : σ m ≤ σ m * σ (P ^ b) := Nat.le_mul_of_pos_right _ h1
  nlinarith

/-- **Upper cut** (oddk3 line 73 and line 100): if σ(c) > R and σ(c) ≥ K·c, then no x = c·t·P^a with
gcd(c,t) = 1, t ≥ 1, P prime, P ∤ c·t, a ≥ 1 satisfies σ(x) = K·x + R (c's own candidates are t = 1). -/
theorem upper_cut (K R c t P a : ℕ) (hct : Nat.Coprime c t) (ht : 0 < t)
    (hs : R < σ c) (hK : K * c ≤ σ c) (hP : P.Prime) (hPm : ¬ P ∣ c * t) (ha : 1 ≤ a) :
    σ (c * t * P ^ a) ≠ K * (c * t * P ^ a) + R := by
  intro h
  have hmt : σ (c * t) = σ c * σ t := by rw [σ, isMultiplicative_sigma.map_mul_of_coprime hct]
  have hst : t ≤ σ t := sigma_ge_self t ht
  have h1 : 1 ≤ σ t := by omega
  have hU := lemmaU K R (c * t) P a hP hPm ha h (by
    rw [hmt]; calc R < σ c := hs
      _ ≤ σ c * σ t := Nat.le_mul_of_pos_right _ h1)
  rw [hmt] at hU
  have : K * c * t ≤ σ c * σ t := Nat.mul_le_mul hK hst
  nlinarith

/-- **Exact formula, a = 1** (oddk3 line 75): D·P + R = s, with s = σ(m) and D = K·m − s. -/
theorem formula_a1 (K R m P : ℕ) (hP : P.Prime) (hPm : ¬ P ∣ m) (hD : σ m < K * m)
    (h : σ (m * P ^ 1) = K * (m * P ^ 1) + R) : (K * m - σ m) * P + R = σ m := by
  rw [sigma_mul_prime_pow hP hPm, sigma_prime_pow_succ P 0 hP] at h
  simp at h
  obtain ⟨D, hDd⟩ := Nat.exists_eq_add_of_lt hD
  have hKm : K * m - σ m = D + 1 := by omega
  rw [hKm]
  have : K * (m * P) = (σ m + D + 1) * P := by rw [← mul_assoc, hDd]
  rw [this] at h
  nlinarith

/-- (★) for a ≥ 2, the two-sided window: D(P−1) < s, valid for every s (used by both branches). -/
theorem window_upper (K R m P b : ℕ) (hP : P.Prime) (hPm : ¬ P ∣ m) (hD : σ m < K * m)
    (h : σ (m * P ^ (b + 2)) = K * (m * P ^ (b + 2)) + R) :
    (K * m - σ m) * (P - 1) < σ m := by
  rw [sigma_mul_prime_pow hP hPm, sigma_prime_pow_succ P (b + 1) hP] at h
  have hgeo := sigma_prime_pow_geom P (b + 1) hP
  set S1 := σ (P ^ (b + 1))
  set Q := P ^ (b + 2)
  obtain ⟨D, hDd⟩ := Nat.exists_eq_add_of_lt hD
  have hKm : K * m - σ m = D + 1 := by omega
  rw [hKm]
  have hQ : 0 < Q := pow_pos hP.pos _
  -- s·S1 = (D+1)·Q + R
  have e1 : σ m * S1 = (D + 1) * Q + R := by
    have : K * (m * Q) = (σ m + D + 1) * Q := by rw [← mul_assoc, hDd]
    rw [this] at h; nlinarith
  -- (D+1)(P-1)·Q ≤ s(P-1)S1 = s(Q - 1) < s·Q
  by_contra hc; push Not at hc
  have hs0 : 0 < σ m := sigma_pos m (by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at hD
    · exact h0)
  have e2 : (D + 1) * (P - 1) * Q ≤ σ m * (P - 1) * S1 := by
    have : (D + 1) * Q ≤ σ m * S1 := by omega
    calc (D + 1) * (P - 1) * Q = (P - 1) * ((D + 1) * Q) := by ring
      _ ≤ (P - 1) * (σ m * S1) := Nat.mul_le_mul_left _ this
      _ = σ m * (P - 1) * S1 := by ring
  have e3 : σ m * Q ≤ (D + 1) * (P - 1) * Q := Nat.mul_le_mul_right _ hc
  have e4 : σ m * ((P - 1) * S1) + σ m = σ m * Q := by rw [← mul_add_one, hgeo]
  nlinarith

/-- **Exact formula, a ≥ 2** (oddk3 line 76): if s > R then s < D·P < s + D, D ∤ s, P = ⌊s/D⌋ + 1. -/
theorem formula_a2 (K R m P b : ℕ) (hP : P.Prime) (hPm : ¬ P ∣ m) (hD : σ m < K * m)
    (hs : R < σ m) (h : σ (m * P ^ (b + 2)) = K * (m * P ^ (b + 2)) + R) :
    σ m < (K * m - σ m) * P ∧ (K * m - σ m) * P < σ m + (K * m - σ m) ∧
      ¬ (K * m - σ m) ∣ σ m ∧ P = σ m / (K * m - σ m) + 1 := by
  have hup := window_upper K R m P b hP hPm hD h
  rw [sigma_mul_prime_pow hP hPm, sigma_prime_pow_succ P (b + 1) hP,
    sigma_prime_pow_succ P b hP] at h
  set D := K * m - σ m with hDdef
  have hD1 : 1 ≤ D := by omega
  have hKm : K * m = σ m + D := by omega
  set s := σ m
  have hS0 : 1 ≤ σ (P ^ b) := sigma_pos _ (pow_pos hP.pos _)
  have hP1 : 1 ≤ P := hP.one_lt.le
  -- lower: D·P > s
  have hlow : s < D * P := by
    have e1 : s * (P ^ (b + 1) + σ (P ^ b)) = D * P ^ (b + 2) + R := by
      have : K * (m * P ^ (b + 2)) = (s + D) * P ^ (b + 2) := by rw [← mul_assoc, hKm]
      rw [this] at h; nlinarith
    by_contra hc; push Not at hc
    have hq : 0 < P ^ (b + 1) := pow_pos hP.pos _
    have : D * P * P ^ (b + 1) ≤ s * P ^ (b + 1) := Nat.mul_le_mul_right _ hc
    have : D * P ^ (b + 2) = D * P * P ^ (b + 1) := by ring
    nlinarith
  have hupp : D * P < s + D := by
    have : D * (P - 1) + D = D * P := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hP1]
    omega
  refine ⟨hlow, hupp, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    rw [hc] at hlow hupp
    have h1 : c < P := by
      by_contra h'; push Not at h'; have := Nat.mul_le_mul_left D h'; omega
    have h2 : P < c + 1 := by
      by_contra h'; push Not at h'; have := Nat.mul_le_mul_left D h'
      rw [mul_add_one] at this; omega
    omega
  · have hdm := Nat.div_add_mod s D
    have hml := Nat.mod_lt s (show 0 < D by omega)
    set q := s / D
    set r := s % D
    have h1 : q < P := by
      by_contra h'; push Not at h'; have := Nat.mul_le_mul_left D h'; omega
    have h2 : P < q + 2 := by
      by_contra h'; push Not at h'; have := Nat.mul_le_mul_left D h'
      rw [show D * (q + 2) = D * q + D + D by ring] at this; omega
    omega

/-- **Small branch** (oddk3 `handle_small`, D > 0): if s ≤ R and s < K·m then a = 1 is impossible
and for a ≥ 2, (P − 1)·D < s, i.e. P ≤ ⌊(s−1)/D⌋ + 1. -/
theorem small_branch (K R m P a : ℕ) (hP : P.Prime) (hPm : ¬ P ∣ m) (hD : σ m < K * m)
    (hsR : σ m ≤ R) (ha : 1 ≤ a) (h : σ (m * P ^ a) = K * (m * P ^ a) + R) :
    2 ≤ a ∧ P ≤ (σ m - 1) / (K * m - σ m) + 1 := by
  have ha2 : 2 ≤ a := by
    by_contra h1
    have : a = 1 := by omega
    subst this
    have := formula_a1 K R m P hP hPm hD h
    have : 1 ≤ (K * m - σ m) * P := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) hP.ne_zero)
    omega
  refine ⟨ha2, ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha2
  have hw := window_upper K R m P b hP hPm hD h
  have hD0 : 0 < K * m - σ m := by omega
  have : P - 1 ≤ (σ m - 1) / (K * m - σ m) := by
    rw [Nat.le_div_iff_mul_le hD0]; rw [mul_comm]; omega
  omega

/-- For K = 3, R = 5 the branch `D ≤ 0 with s ≤ R` is unreachable: σ(m) ≤ 5 ⇒ σ(m) < 3m. -/
theorem small_D_pos (m : ℕ) (hm : 0 < m) (hs : σ m ≤ 5) : σ m < 3 * m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this; simp [σ]
  · have hge : m + 1 ≤ σ m := by
      have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
        intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with h1 | h1 <;> rw [h1] <;> simp <;> omega
      have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
      rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at this
      rw [σ, sigma_one_apply]; omega
    have : m ≤ 4 := by omega
    interval_cases m
    · rw [sigma_prime 2 Nat.prime_two]; norm_num
    · rw [sigma_prime 3 Nat.prime_three]; norm_num
    · have : σ 4 = 7 := by
        rw [show (4:ℕ) = 2 ^ 2 by norm_num, σ, sigma_one_apply_prime_pow Nat.prime_two]
        simp [Finset.sum_range_succ]
      omega

/-- **Coprime-extension prune (b′)**: gcd(c,t) = 1, t > 1, σ(c) ≥ K·c ⇒ σ(ct) ≥ K·ct + K·c;
so if K·c > C no coprime extension c·t (t > 1) satisfies σ = K·x + C. -/
theorem coprime_extension (K C c t : ℕ) (hct : Nat.Coprime c t) (ht : 1 < t)
    (hK : K * c ≤ σ c) : K * (c * t) + K * c ≤ σ (c * t) ∧ (C < K * c → σ (c * t) ≠ K * (c * t) + C) := by
  have hmt : σ (c * t) = σ c * σ t := by rw [σ, isMultiplicative_sigma.map_mul_of_coprime hct]
  have hst : t + 1 ≤ σ t := by
    have hsub : ({1, t} : Finset ℕ) ⊆ t.divisors := by
      intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h1 | h1 <;> rw [h1] <;> simp <;> omega
    have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
    rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at this
    rw [σ, sigma_one_apply]; omega
  have key : K * (c * t) + K * c ≤ σ (c * t) := by
    rw [hmt]
    calc K * (c * t) + K * c = K * c * (t + 1) := by ring
      _ ≤ σ c * σ t := Nat.mul_le_mul hK hst
  exact ⟨key, fun hC h => by omega⟩

/-- **Lemma M**: for u, n ≥ 1, σ(u·n) + u ≥ u·σ(n) + σ(u)  (i.e. σ(un) ≥ uσ(n) + σ(u) − u). -/
theorem lemmaM (u n : ℕ) (hu : 0 < u) (hn : 0 < n) : u * σ n + σ u ≤ σ (u * n) + u := by
  classical
  let A : Finset ℕ := n.divisors.image (fun d => u * d)
  let B : Finset ℕ := u.properDivisors
  have hA : ∑ d ∈ A, d = u * σ n := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hu h), σ, sigma_one_apply,
      Finset.mul_sum]
  have hB : ∑ d ∈ B, d + u = σ u := by
    rw [σ, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hyA
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have := (Nat.mem_properDivisors.1 hyB).2
    nlinarith
  have hsub : A ∪ B ⊆ (u * n).divisors := by
    intro y hy
    rcases Finset.mem_union.1 hy with hyA | hyB
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hyA
      exact Nat.mem_divisors.2 ⟨Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors hd),
        by positivity⟩
    · exact Nat.mem_divisors.2 ⟨Dvd.dvd.mul_right (Nat.mem_properDivisors.1 hyB).1 n,
        by positivity⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_union hdisj, hA] at hle
  have g1 : σ (u * n) = ∑ d ∈ (u * n).divisors, d := by rw [σ, sigma_one_apply]
  omega

/-- Lemma M corollary used by oddprim128 `process()` (lines 51, 55): if σ(n) = K·n + e and
x = u·n satisfies σ(x) = K·x + R, then u·e + σ(u) ≤ R + u; hence u·e + [u > 1] ≤ R. -/
theorem lemmaM_bound (K R e u n : ℕ) (hu : 0 < u) (hn : 0 < n) (hsn : σ n = K * n + e)
    (h : σ (u * n) = K * (u * n) + R) :
    u * e + σ u ≤ R + u ∧ (1 < u → u * e + 1 ≤ R) ∧ e ≤ R := by
  have hM := lemmaM u n hu hn
  rw [hsn, h] at hM
  have e1 : u * e + σ u ≤ R + u := by nlinarith
  refine ⟨e1, fun hu1 => ?_, ?_⟩
  · have hsub : ({1, u} : Finset ℕ) ⊆ u.divisors := by
      intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with h1 | h1 <;> rw [h1] <;> simp <;> omega
    have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
    rw [Finset.sum_insert (by simp; omega), Finset.sum_singleton] at this
    have : u + 1 ≤ σ u := by rw [σ, sigma_one_apply]; omega
    omega
  · have : u ≤ σ u := sigma_ge_self u hu
    have : e ≤ u * e := Nat.le_mul_of_pos_left e hu
    omega

/-- abundancy is monotone under divisibility: d ∣ n ⇒ σ(d)·n ≤ σ(n)·d. -/
theorem abund_mono (d n : ℕ) (hn : 0 < n) (hd : d ∣ n) : σ d * n ≤ σ n * d := by
  obtain ⟨u, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hM := lemmaM u d hu0 hd0
  have hsu : u ≤ σ u := sigma_ge_self u hu0
  rw [mul_comm u d] at hM
  nlinarith

/-- Every x > 0 with σ(x) ≥ K·x has a primitive non-deficient divisor n: K·n ≤ σ(n) and every proper
divisor d of n has σ(d) < K·d (oddprim128 searches exactly these n, then x = u·n). -/
theorem exists_primitive (K x : ℕ) (hx : 0 < x) (h : K * x ≤ σ x) :
    ∃ n, n ∣ x ∧ 0 < n ∧ K * n ≤ σ n ∧ ∀ d, d ∣ n → d < n → σ d < K * d := by
  classical
  have hex : ∃ n, n ∣ x ∧ 0 < n ∧ K * n ≤ σ n := ⟨x, dvd_refl x, hx, h⟩
  let n := Nat.find hex
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨n, h1, h2, h3, fun d hd hdn => ?_⟩
  by_contra hc; push Not at hc
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd h2
  exact Nat.find_min hex hdn ⟨hd.trans h1, hd0, hc⟩

/-- oddprim128 leaf range, upper end (line 81): n = d·P non-deficient with D = K·d − σ(d) > 0
⇒ P·D ≤ σ(d), i.e. P ≤ ⌊σ(d)/D⌋. -/
theorem leaf_hi (K d P : ℕ) (hP : P.Prime) (hPd : ¬ P ∣ d) (hD : σ d < K * d)
    (h : K * (d * P) ≤ σ (d * P)) : P ≤ σ d / (K * d - σ d) := by
  have e := sigma_mul_prime_pow hP hPd 1
  rw [pow_one, sigma_prime P hP] at e
  rw [e] at h
  rw [Nat.le_div_iff_mul_le (by omega)]
  obtain ⟨D, hDd⟩ := Nat.exists_eq_add_of_lt hD
  have : K * d - σ d = D + 1 := by omega
  rw [this]
  have : K * (d * P) = (σ d + D + 1) * P := by rw [← mul_assoc, hDd]
  rw [this] at h
  nlinarith

/-- oddprim128 leaf range, lower end (line 86): if d' = d/p (a maximal divisor of d) has
D' = K·d' − σ(d') > 0 and d'·P is deficient, then P ≥ ⌊σ(d')/D'⌋ + 1. -/
theorem leaf_lo (K d' P : ℕ) (hP : P.Prime) (hPd : ¬ P ∣ d') (hD : σ d' < K * d')
    (h : σ (d' * P) < K * (d' * P)) : σ d' / (K * d' - σ d') + 1 ≤ P := by
  have e := sigma_mul_prime_pow hP hPd 1
  rw [pow_one, sigma_prime P hP] at e
  rw [e] at h
  obtain ⟨D, hDd⟩ := Nat.exists_eq_add_of_lt hD
  have hKd : K * d' - σ d' = D + 1 := by omega
  rw [hKd, Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul (by omega)]
  have : K * (d' * P) = (σ d' + D + 1) * P := by rw [← mul_assoc, hDd]
  rw [this] at h
  nlinarith

end A076495
