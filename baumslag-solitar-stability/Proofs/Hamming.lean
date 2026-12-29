module
public import Proofs.Local
public import Mathlib.Tactic.Group
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical
variable {X : Type} [Fintype X]

theorem nonneg (g h : Perm X) : 0 ≤ dist g h := by unfold dist; positivity

theorem bounded (g h : Perm X) : dist g h ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr hammingDist_le_card_fintype

@[simp] theorem self (g : Perm X) : dist g g = 0 := by simp [dist]

theorem symm (g h : Perm X) : dist g h = dist h g := by
  unfold dist; rw [hammingDist_comm]

theorem tri (g h k : Perm X) : dist g k ≤ dist g h + dist h k := by
  unfold dist
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hammingDist_triangle _ _ _)) (by positivity)

@[simp] theorem left (g h k : Perm X) : dist (g*h) (g*k) = dist h k := by
  unfold dist
  rw [hammingDist,hammingDist]
  simp [Perm.mul_apply,g.injective.eq_iff]

@[simp] theorem right (g h k : Perm X) : dist (g*k) (h*k) = dist g h := by
  unfold dist
  rw [hammingDist,hammingDist]
  congr 2
  refine card_bij' (fun x _ => k x) (fun x _ => k⁻¹ x) ?_ ?_ ?_ ?_
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x hx; apply mem_filter.mpr; exact ⟨mem_univ _,by simpa using (mem_filter.mp hx).2⟩
  · intro x _; simp
  intro x _; simp

@[simp] theorem inv (g h : Perm X) : dist g⁻¹ h⁻¹ = dist g h := by
  rw [← left g,← right _ _ h,mul_inv_cancel,inv_mul_cancel_right,one_mul,symm]

theorem mul (a b c d : Perm X) : dist (a*b) (c*d) ≤ dist a c + dist b d := by
  simpa using tri (a*b) (c*b) (c*d)

theorem power (a b : Perm X) (n : ℕ) : dist (a^n) (b^n) ≤ n * dist a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith [mul (a^n) a (b^n) b]

theorem zpower (a b : Perm X) (z : ℤ) : dist (a^z) (b^z) ≤ z.natAbs * dist a b := by
  cases z with
  | ofNat n => simpa using power a b n
  | negSucc n =>
    change dist (a ^ (-(↑(n+1 : ℕ) : ℤ))) (b ^ (-(↑(n+1 : ℕ) : ℤ))) ≤ ((n+1 : ℕ) : ℝ) * dist a b
    rw [zpow_neg,zpow_neg,inv,zpow_natCast,zpow_natCast]
    exact power a b _

theorem apart [Nonempty X] {g h : Perm X} (m : ∀ x, g x ≠ h x) : dist g h = 1 := by
  have p := Fintype.card_pos (α := X)
  unfold dist
  rw [hammingDist,filter_true_of_mem (fun x _ => m x),card_univ,div_self (by positivity)]

end BSStability
