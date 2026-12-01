import A076495
open A076495 Finset
-- must FAIL: the 5 ∤ x threshold is sharp; with 17 table primes (adding 61) the product exceeds 15/4
example : ∏ i ∈ range 17, g (o3 i) ≤ 15 / 4 := by simp [Finset.prod_range_succ, g, o3, pr3]; norm_num
