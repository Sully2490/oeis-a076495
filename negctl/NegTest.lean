import A076495
open A076495
-- must FAIL: wrong OEIS value (a(3) is 4, not 9)
theorem neg_wrong_value : a 3 = 9 := a_eq_of (by norm_num) (by decide +kernel) (by decide +kernel)
