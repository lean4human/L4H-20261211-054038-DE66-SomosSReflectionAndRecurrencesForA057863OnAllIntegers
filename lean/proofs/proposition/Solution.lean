import Target

open scoped BigOperators

private def Somos.sign (e : ℤ) : ℤ := ((-1 : ℤˣ) ^ e : ℤˣ)

private theorem Somos.sign_add (a b : ℤ) : Somos.sign (a + b) = Somos.sign a * Somos.sign b := by
  simp [Somos.sign, zpow_add]

private theorem Somos.sign_mul_self (a : ℤ) : Somos.sign a * Somos.sign a = 1 := by
  have h : (-1 : ℤˣ) ^ a * (-1 : ℤˣ) ^ a = 1 := by
    rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  exact congrArg (fun u : ℤˣ => (u : ℤ)) h

private theorem Somos.sign_neg (a : ℤ) : Somos.sign (-a) = Somos.sign a := by
  calc
    Somos.sign (-a) = Somos.sign (-a) * (Somos.sign a * Somos.sign a) := by
      rw [Somos.sign_mul_self, mul_one]
    _ = Somos.sign a := by
      rw [← mul_assoc, ← Somos.sign_add, neg_add_cancel]
      simp [Somos.sign]

private theorem Somos.reflection (n : ℤ) :
    bExt n = Somos.sign ((n + 1) / 2) * bExt (-n - 1) := by
  by_cases hn : 0 ≤ n
  · have hr : ¬ 0 ≤ -n - 1 := by omega
    rw [bExt, ite_eq_left hn, bExt, ite_eq_right hr]
    rw [show -(-n - 1) - 1 = n by omega]
    change bSeq n.toNat = Somos.sign ((n + 1) / 2) *
      (Somos.sign ((n + 1) / 2) * bSeq n.toNat)
    rw [← mul_assoc, Somos.sign_mul_self, one_mul]
  · have hr : 0 ≤ -n - 1 := by omega
    rw [bExt, ite_eq_right hn, bExt, ite_eq_left hr]
    have he : ((-n - 1) + 1) / 2 = -((n + 1) / 2) := by omega
    change Somos.sign (((-n - 1) + 1) / 2) * bSeq (-n - 1).toNat =
      Somos.sign ((n + 1) / 2) * bSeq (-n - 1).toNat
    rw [he, Somos.sign_neg]

private theorem Somos.bSeq_succ (m : ℕ) :
    bSeq (m + 1) = bSeq m * (Nat.doubleFactorial (2 * m + 1) : ℤ) := by
  unfold bSeq
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

private theorem Somos.bExt_nat (m : ℕ) : bExt (m : ℤ) = bSeq m := by
  simp [bExt]

private theorem Somos.quadratic_nonneg (m : ℕ) :
    bExt ((m : ℤ) + 2) * bExt m = (2 * (m : ℤ) + 3) * bExt ((m : ℤ) + 1) ^ 2 := by
  rw [← show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; rfl,
    ← show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl]
  simp only [Somos.bExt_nat]
  rw [show m + 2 = (m + 1) + 1 by omega, Somos.bSeq_succ (m + 1), Somos.bSeq_succ m,
    show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]
  push_cast
  ring

private theorem Somos.quadratic (n : ℤ) :
    bExt (n + 1) * bExt (n - 1) = (2 * n + 1) * bExt n ^ 2 := by
  by_cases hp : 1 ≤ n
  · let m := (n - 1).toNat
    have hm : n = (m : ℤ) + 1 := by omega
    rw [hm, show ∀ z : ℤ, z + 1 + 1 = z + 2 by omega, add_sub_cancel_right]
    convert Somos.quadratic_nonneg m using 1
    ring
  by_cases hn : n ≤ -2
  · let m := (-(n + 1)).toNat
    have hm : -(n + 1) = (m : ℤ) := by omega
    have hpos : 1 ≤ (m : ℤ) := by omega
    have h := Somos.quadratic_nonneg (m - 1)
    have hc : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hc] at h
    rw [show (m : ℤ) - 1 + 2 = (m : ℤ) + 1 by omega, sub_add_cancel] at h
    rw [Somos.reflection (n + 1), Somos.reflection (n - 1), Somos.reflection n,
      show -(n + 1) - 1 = (m : ℤ) - 1 by omega,
      show -(n - 1) - 1 = (m : ℤ) + 1 by omega, show -n - 1 = (m : ℤ) by omega]
    have hsign : Somos.sign ((n + 1 + 1) / 2) * Somos.sign ((n - 1 + 1) / 2) = -1 := by
      rw [← Somos.sign_add, show (n + 1 + 1) / 2 + (n - 1 + 1) / 2 = n / 2 + n / 2 + 1 by omega,
        Somos.sign_add, Somos.sign_add, Somos.sign_mul_self, one_mul]
      simp [Somos.sign]
    have hsq : Somos.sign ((n + 1) / 2) ^ 2 = 1 := by rw [pow_two, Somos.sign_mul_self]
    rw [mul_mul_mul_comm, hsign, mul_pow, hsq, one_mul, mul_comm (bExt ((m : ℤ) - 1)), h]
    rw [show 2 * n + 1 = -(2 * (m : ℤ) + 1) by omega]
    ring
  have hcases : n = -1 ∨ n = 0 := by omega
  rcases hcases with rfl | rfl <;> decide

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  refine ⟨Somos.reflection n, Somos.quadratic n, ?_⟩
  have h₁ := Somos.quadratic (n + 1)
  have h₂ := Somos.quadratic (n + 2)
  rw [show n + 1 - 1 = n by omega, show n + 1 + 1 = n + 2 by omega] at h₁
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 + 1 = n + 3 by omega] at h₂
  linear_combination bExt (n + 2) ^ 2 * h₁ + bExt (n + 1) ^ 2 * h₂
