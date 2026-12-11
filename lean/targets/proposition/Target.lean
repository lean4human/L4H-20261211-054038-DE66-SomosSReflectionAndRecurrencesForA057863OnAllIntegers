import Mathlib

-- A057863: b_n = \prod_{k=1}^n (2k-1)!!  (defining product in the source)
def bSeq (n : ℕ) : ℤ := ∏ k ∈ Finset.Icc 1 n, ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℤ)

-- Signed extension to ℤ (source): for m ≥ 0, b_{-m-1} = (-1)^{⌊(m+1)/2⌋} b_m.
-- Integer division `/ 2` on ℤ is floor division for the positive divisor 2.
def bExt (n : ℤ) : ℤ :=
  if 0 ≤ n then bSeq n.toNat
  else (((-1 : ℤˣ) ^ (((-n - 1) + 1) / 2) : ℤˣ) : ℤ) * bSeq (-n - 1).toNat

def wishpool_target_prop : Prop :=
  ∀ n : ℤ,
    bExt n = (((-1 : ℤˣ) ^ ((n + 1) / 2) : ℤˣ) : ℤ) * bExt (-n - 1) ∧
    bExt (n + 1) * bExt (n - 1) = (2 * n + 1) * bExt n ^ 2 ∧
    bExt n * bExt (n + 2) ^ 3 + bExt (n + 1) ^ 3 * bExt (n + 3)
      = (4 * n + 8) * bExt (n + 1) ^ 2 * bExt (n + 2) ^ 2
