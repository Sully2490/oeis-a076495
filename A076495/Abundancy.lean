import A076495.Parity

/-!
# Abundancy bounds: Lemma A, the consecutive-prime comparison, Lemma B (lowcut)
-/

open ArithmeticFunction Finset

namespace A076495

/-- g(q) = q/(q-1) in ℚ -/
noncomputable def g (q : ℕ) : ℚ := (q : ℚ) / ((q : ℚ) - 1)

lemma g_pos {q : ℕ} (hq : 2 ≤ q) : 0 < g q := by
  unfold g
  have : (2:ℚ) ≤ q := by exact_mod_cast hq
  apply div_pos <;> linarith

lemma one_le_g {q : ℕ} (hq : 2 ≤ q) : 1 ≤ g q := by
  unfold g
  have : (2:ℚ) ≤ q := by exact_mod_cast hq
  rw [le_div_iff₀ (by linarith)]; linarith

lemma g_anti {q r : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r) : g r ≤ g q := by
  unfold g
  have h1 : (2:ℚ) ≤ q := by exact_mod_cast hq
  have h2 : (q:ℚ) ≤ r := by exact_mod_cast hqr
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- f(T) = ∏_{q ∈ T} q/(q-1) -/
noncomputable def f (T : Finset ℕ) : ℚ := ∏ q ∈ T, g q

/-- Lemma A, prime power: σ(p^k)/p^k < p/(p-1). -/
lemma sigma_prime_pow_lt (p k : ℕ) (hp : p.Prime) :
    (σ (p ^ k) : ℚ) < (p : ℚ) ^ k * g p := by
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
  rw [σ, sigma_one_apply_prime_pow hp]
  push_cast
  unfold g
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith), geom_sum_mul]
  rw [pow_succ]; linarith

/-- Lemma A: for n > 1, σ(n)/n < ∏_{p | n} p/(p-1); and ≤ for n ≥ 1. -/
theorem sigma_lt_prod (n : ℕ) : 1 < n → (σ n : ℚ) < n * f n.primeFactors := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    rw [Nat.primeFactors_prime_pow hk.ne' hp, f, prod_singleton]
    push_cast
    exact sigma_prime_pow_lt p k hp
  | zero => intro h; omega
  | one => intro h; omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ea := iha ha
    have eb := ihb hb
    rw [σ, isMultiplicative_sigma.map_mul_of_coprime hab, Nat.Coprime.primeFactors_mul hab, f,
      prod_union hab.disjoint_primeFactors]
    rw [σ, f] at ea eb
    push_cast
    have hsa : (0:ℚ) ≤ (sigma 1 a : ℚ) := by positivity
    have hsb : (0:ℚ) < (sigma 1 b : ℚ) := by
      have : 0 < sigma 1 b := by
        rw [sigma_one_apply]; exact Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
          ⟨1, Nat.one_mem_divisors.2 (by omega)⟩
      exact_mod_cast this
    calc (sigma 1 a : ℚ) * (sigma 1 b) < (a * ∏ q ∈ a.primeFactors, g q) * (b * ∏ q ∈ b.primeFactors, g q) := by
          apply mul_lt_mul'' ea eb hsa hsb.le
      _ = _ := by ring

theorem sigma_le_prod (n : ℕ) (hn : 0 < n) : (σ n : ℚ) ≤ n * f n.primeFactors := by
  rcases Nat.lt_or_ge 1 n with h | h
  · exact (sigma_lt_prod n h).le
  · have : n = 1 := by omega
    subst this; simp [f, σ]

/-- Hypotheses describing `o 0 < o 1 < … < o (n0-1)` as the consecutive primes from `p`
(the C table slice `pr[i..npr-1]`). -/
structure ConsecPrimes (p n0 : ℕ) (o : ℕ → ℕ) : Prop where
  mono : ∀ i j, i < j → j < n0 → o i < o j
  two_le : ∀ i, i < n0 → 2 ≤ o i
  cons : ∀ w, w < n0 → ∀ q, q.Prime → p ≤ q → q < o w → ∃ i, i < w ∧ o i = q

/-- Comparison lemma: a set T of w ≤ n0 primes ≥ p has ∏T ≥ o 0 ⋯ o (w-1) and f T ≤ ∏ g(o i). -/
theorem compare_consec (p n0 : ℕ) (o : ℕ → ℕ) (ho : ConsecPrimes p n0 o) :
    ∀ k, ∀ T : Finset ℕ, T.card = k → (∀ q ∈ T, q.Prime ∧ p ≤ q) → k ≤ n0 →
      (∏ i ∈ range k, o i) ≤ ∏ q ∈ T, q ∧ f T ≤ ∏ i ∈ range k, g (o i) := by
  intro k
  induction k with
  | zero =>
    intro T hT _ _
    rw [card_eq_zero] at hT; subst hT; simp [f]
  | succ k ih =>
    intro T hT hp hk
    have hne : T.Nonempty := by rw [← card_pos]; omega
    set M := T.max' hne with hM
    have hMT : M ∈ T := max'_mem T hne
    set T' := T.erase M
    have hT' : T'.card = k := by rw [card_erase_of_mem hMT]; omega
    have hp' : ∀ q ∈ T', q.Prime ∧ p ≤ q := fun q hq => hp q (mem_of_mem_erase hq)
    obtain ⟨ih1, ih2⟩ := ih T' hT' hp' (by omega)
    -- o k ≤ M
    have hoM : o k ≤ M := by
      by_contra hlt
      push Not at hlt
      have hsub : T ⊆ (range k).image o := by
        intro q hq
        have hqM : q ≤ M := le_max' T q hq
        obtain ⟨i, hi, hiq⟩ := ho.cons k (by omega) q (hp q hq).1 (hp q hq).2 (by omega)
        exact mem_image.2 ⟨i, mem_range.2 hi, hiq⟩
      have := card_le_card hsub
      have := card_image_le (s := range k) (f := o)
      simp at this; omega
    have hM2 : 2 ≤ M := (hp M hMT).1.two_le
    constructor
    · rw [prod_range_succ, ← mul_prod_erase T (fun q => q) hMT]
      rw [mul_comm]
      exact Nat.mul_le_mul hoM ih1
    · unfold f at ih2 ⊢
      rw [prod_range_succ, ← mul_prod_erase T g hMT, mul_comm]
      have hgo : g M ≤ g (o k) := g_anti (ho.two_le k (by omega)) hoM
      have h0 : 0 ≤ ∏ x ∈ T.erase M, g x :=
        prod_nonneg (fun q hq => (g_pos (hp' q hq).1.two_le).le)
      have h1 : 0 ≤ g (o k) := (g_pos (ho.two_le k (by omega))).le
      exact mul_le_mul ih2 hgo (g_pos hM2).le
        (prod_nonneg (fun i hi => (g_pos (ho.two_le i (by simp at hi; omega))).le))

/-- If o 0 ⋯ o J > B (table not exhausted: J < n0) and ∏T ≤ B, then |T| ≤ J and f T ≤ ∏_{i<J} g(o i). -/
theorem card_and_f_bound (p n0 J B : ℕ) (o : ℕ → ℕ) (ho : ConsecPrimes p n0 o) (hJ : J < n0)
    (hB : B < ∏ i ∈ range (J + 1), o i) (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime ∧ p ≤ q)
    (hT : ∏ q ∈ T, q ≤ B) : T.card ≤ J ∧ f T ≤ ∏ i ∈ range J, g (o i) := by
  have hcard : T.card ≤ J := by
    by_contra hc
    push Not at hc
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := T) (n := J + 1) (by omega)
    obtain ⟨h1, _⟩ := compare_consec p n0 o ho (J + 1) S hSc (fun q hq => hp q (hS hq)) (by omega)
    have : ∏ q ∈ S, q ≤ ∏ q ∈ T, q :=
      prod_le_prod_of_subset_of_one_le' hS (fun q hq _ => (hp q hq).1.one_lt.le)
    omega
  refine ⟨hcard, ?_⟩
  obtain ⟨_, h2⟩ := compare_consec p n0 o ho T.card T rfl hp (by omega)
  refine h2.trans ?_
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard
  rw [hd, prod_range_add]
  have h0 : 0 ≤ ∏ i ∈ range T.card, g (o i) :=
    prod_nonneg (fun i hi => (g_pos (ho.two_le i (by simp at hi; omega))).le)
  have h1 : 1 ≤ ∏ i ∈ range d, g (o (T.card + i)) :=
    Finset.one_le_prod (fun i hi => one_le_g (ho.two_le _ (by simp at hi; omega)))
  nlinarith

lemma prod_primeFactors_le (t : ℕ) (ht : 0 < t) : ∏ q ∈ t.primeFactors, q ≤ t :=
  Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)

lemma sigma_pos (n : ℕ) (hn : 0 < n) : 0 < σ n := by
  rw [σ, sigma_one_apply]
  exact Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi) ⟨1, Nat.one_mem_divisors.2 (by omega)⟩

/-- **Lemma B (lowcut)**, exactly as used by `lowcut()` in oddk3.c / oddprim128.c:
`o` is the consecutive-prime slice starting at the next candidate prime `p`; J < n0 means the table
did not run out; `N / n < o 0 ⋯ o J` is the loop-exit condition `np > L`; the cut fires when
`σ(n)·∏_{i<J} o i ≤ K·n·∏_{i<J}(o i − 1)`. Then every x = n·t with t > 1, all primes of t ≥ p,
all primes of n < p, and x ≤ N, has σ(x) < K·x. -/
theorem lowcut_sound (K N n t p n0 J : ℕ) (o : ℕ → ℕ) (ho : ConsecPrimes p n0 o) (hJ : J < n0)
    (hB : N / n < ∏ i ∈ range (J + 1), o i)
    (hn : 0 < n) (ht : 1 < t)
    (hnp : ∀ q, q.Prime → q ∣ n → q < p) (htp : ∀ q, q.Prime → q ∣ t → p ≤ q)
    (hx : n * t ≤ N)
    (hcut : σ n * ∏ i ∈ range J, o i ≤ K * n * ∏ i ∈ range J, (o i - 1)) :
    σ (n * t) < K * (n * t) := by
  have hcop : Nat.Coprime n t := by
    apply Nat.coprime_of_dvd
    intro q hq hqn hqt
    have := hnp q hq hqn; have := htp q hq hqt; omega
  have htB : t ≤ N / n := by
    rw [Nat.le_div_iff_mul_le hn]; linarith
  have hT : ∀ q ∈ t.primeFactors, q.Prime ∧ p ≤ q := by
    intro q hq
    have hq' := Nat.mem_primeFactors.1 hq
    exact ⟨hq'.1, htp q hq'.1 hq'.2.1⟩
  obtain ⟨_, hf⟩ := card_and_f_bound p n0 J (N / n) o ho hJ hB t.primeFactors hT
    ((prod_primeFactors_le t (by omega)).trans htB)
  -- ∏ g (o i) = ∏ o i / ∏ (o i - 1)
  have hpos : ∀ i ∈ range J, (0:ℚ) < ((o i : ℕ) : ℚ) - 1 := by
    intro i hi
    have := ho.two_le i (by simp at hi; omega)
    have : (2:ℚ) ≤ o i := by exact_mod_cast this
    linarith
  have hgq : ∏ i ∈ range J, g (o i) = (∏ i ∈ range J, (o i : ℚ)) / ∏ i ∈ range J, ((o i : ℚ) - 1) := by
    unfold g; rw [prod_div_distrib]
  have hcast : ((∏ i ∈ range J, (o i - 1) : ℕ) : ℚ) = ∏ i ∈ range J, ((o i : ℚ) - 1) := by
    push_cast
    apply prod_congr rfl
    intro i hi
    have := ho.two_le i (by simp at hi; omega)
    rw [Nat.cast_sub (by omega)]; simp
  have hcutQ : (σ n : ℚ) * (∏ i ∈ range J, (o i : ℚ)) ≤ K * n * ∏ i ∈ range J, ((o i : ℚ) - 1) := by
    rw [← hcast]; exact_mod_cast hcut
  have hPM : 0 < ∏ i ∈ range J, ((o i : ℚ) - 1) := prod_pos hpos
  have hst := sigma_lt_prod t ht
  rw [σ, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsn : (0:ℚ) < σ n := by exact_mod_cast sigma_pos n hn
  have hft : f t.primeFactors ≤ (∏ i ∈ range J, (o i : ℚ)) / ∏ i ∈ range J, ((o i : ℚ) - 1) := hgq ▸ hf
  have key : (σ n : ℚ) * σ t < K * (n * t) := by
    have htpos : (0:ℚ) < t := by exact_mod_cast (show 0 < t by omega)
    calc (σ n : ℚ) * σ t < σ n * (t * f t.primeFactors) := mul_lt_mul_of_pos_left hst hsn
      _ ≤ σ n * (t * ((∏ i ∈ range J, (o i : ℚ)) / ∏ i ∈ range J, ((o i : ℚ) - 1))) := by
          gcongr
      _ = t * ((σ n * ∏ i ∈ range J, (o i : ℚ)) / ∏ i ∈ range J, ((o i : ℚ) - 1)) := by ring
      _ ≤ t * ((K * n * ∏ i ∈ range J, ((o i : ℚ) - 1)) / ∏ i ∈ range J, ((o i : ℚ) - 1)) := by
          gcongr
      _ = K * (n * t) := by field_simp
  have : ((sigma 1 n * sigma 1 t : ℕ) : ℚ) < ((K * (n * t) : ℕ) : ℚ) := by
    push_cast; exact key
  exact_mod_cast this

end A076495
