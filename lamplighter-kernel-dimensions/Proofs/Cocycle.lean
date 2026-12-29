module

public import Proofs.Statement
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

namespace LampKernel

open Classical Finsupp

def lampAt (i : ℤ) : Lamp := single i 1

@[simp] theorem shift_zero (u : Lamp) : shift 0 u = u := by
  ext i
  simp [shift]; rfl

@[simp] theorem shift_emp (i : ℤ) : shift i 0 = 0 := equivMapDomain_zero

theorem shift_shift (i j : ℤ) (u : Lamp) : shift i (shift j u) = shift (i+j) u := by
  ext k
  simp [shift]
  congr 1

theorem shift_add (i : ℤ) (u v : Lamp) : shift i (u+v) = shift i u + shift i v := by
  ext k
  simp [shift]

theorem shift_lamp (i j : ℤ) : shift i (lampAt j) = lampAt (i+j) :=
  equivMapDomain_single (Equiv.addLeft i) j 1

@[simp] theorem lamp_twice (u : Lamp) : u + u = 0 := by
  ext i
  simp [CharTwo.add_self_eq_zero]

theorem cases_mod_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exact .inl rfl; exact .inr rfl

variable (b : ℕ → Bool)

/-- d₁ = 1 and dₙ₊₂ = 1 − bₙ. The zero value for nonpositive
differences makes the bilinear pairing strictly upper triangular. -/
def coeff (k : ℤ) : ZMod 2 :=
  if k ≤ 0 then 0 else if k = 1 then 1 else if b (k-2).toNat then 0 else 1

def coc (u v : Lamp) : ZMod 2 :=
  u.sum fun i x => v.sum fun j y => coeff b (j-i) * x * y

@[simp] theorem coc_zero (u : Lamp) : coc b 0 u = 0 := by simp [coc]
@[simp] theorem zero_coc (u : Lamp) : coc b u 0 = 0 := by simp [coc]

theorem coc_add_left (u v w : Lamp) : coc b (u+v) w = coc b u w + coc b v w := by
  unfold coc
  rw [sum_add_index']
  · intro i; simp
  · intro i x y; simp [mul_add, add_mul, Finsupp.sum_add]

theorem coc_add_right (u v w : Lamp) : coc b u (v+w) = coc b u v + coc b u w := by
  unfold coc
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro i _
  rw [sum_add_index']
  · intro j; simp
  · intro j x y; simp [mul_add]

theorem coc_shift (z : ℤ) (u v : Lamp) : coc b (shift z u) (shift z v) = coc b u v := by
  simp [coc, shift, sum_equivMapDomain]

theorem coc_lamp (i j : ℤ) : coc b (lampAt i) (lampAt j) = coeff b (j-i) := by
  unfold coc lampAt
  rw [sum_single_index, sum_single_index] <;> simp

@[simp] theorem coc_same (i : ℤ) : coc b (lampAt i) (lampAt i) = 0 := by
  simp [coc_lamp, coeff]

theorem twist_coeff (n : ℕ) :
    coc b (lampAt (n+2)) (lampAt 0) + coc b (lampAt 0) (lampAt (n+2)) =
      if b n then 0 else 1 := by
  simp [coc_lamp, coeff, show ¬ (n : ℤ)+2 ≤ 0 by omega, show (n : ℤ)+2 ≠ 1 by omega]

end LampKernel
