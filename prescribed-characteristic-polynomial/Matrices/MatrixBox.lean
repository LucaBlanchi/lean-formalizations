module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section


/-! Counting integral diagonal blocks with entrywise bounds (§2). -/
namespace Matrices

private theorem residue_eq_of_bound {a b : ℤ} {r : ℝ} (ha : |(a : ℝ)| ≤ r) (hb : |(b : ℝ)| ≤ r)
    (he : (a : ZMod (⌊2 * r⌋₊ + 1)) = ↑b) : a = b := by
  by_contra hn
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he.symm
  have hl : (↑(⌊2 * r⌋₊ + 1) : ℤ) ≤ |a - b| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) (by
      rcases le_or_gt 0 (a - b) with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_neg h, dvd_neg])
  have hr := (Int.cast_le (R := ℝ)).mpr hl
  rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_abs, Int.cast_sub] at hr
  apply (Nat.lt_floor_add_one (2 * r)).not_ge
  refine hr.trans ((abs_sub _ _).trans ?_)
  rw [two_mul]
  exact add_le_add ha hb

theorem matrix_box_card {n : ℕ} (s : Finset (Matrix (Fin n) (Fin n) ℤ))
    (R : Fin n → Fin n → ℝ) (hR : ∀ i j, 0 ≤ R i j)
    (hs : ∀ M ∈ s, ∀ i j, |(M i j : ℝ)| ≤ R i j) :
    (s.card : ℝ) ≤ ∏ i, ∏ j, (1 + 2 * R i j) := by
  let F : s → ((i j : Fin n) → ZMod (⌊2 * R i j⌋₊ + 1)) :=
    fun M i j => ↑(M.val i j)
  have hi : Function.Injective F := by
    intro M N he
    apply Subtype.ext
    ext i j
    exact residue_eq_of_bound (hs M.val M.property i j) (hs N.val N.property i j)
      (congrFun (congrFun he i) j)
  have hn := Fintype.card_le_of_injective F hi
  simp only [Fintype.card_coe, Fintype.card_pi, ZMod.card] at hn
  have hr := (Nat.cast_le (α := ℝ)).mpr hn
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] at hr
  refine hr.trans (Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (fun _ _ =>
    add_nonneg (Nat.cast_nonneg _) zero_le_one)) ?_)
  intro i _
  refine Finset.prod_le_prod₀ (fun _ _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) ?_
  intro j _
  rw [add_comm _ (1 : ℝ)]
  exact add_le_add le_rfl (Nat.floor_le (mul_nonneg zero_le_two (hR i j)))

end Matrices
