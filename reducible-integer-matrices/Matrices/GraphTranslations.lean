module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section


namespace Matrices
open Matrix
noncomputable section

variable {l k : ℕ} (a : Fin l → ℝ) (b : Fin k → ℝ)

abbrev GraphTranslation := ∀ i : Fin l, ∀ j : Fin k, Fin (⌊b j / a i⌋₊ + 1)

def graphTranslation (z : GraphTranslation a b) : Matrix (Fin l) (Fin k) ℤ :=
  Matrix.of fun i j => ((z i j).val : ℤ)

theorem graphTranslation_injective : Function.Injective (graphTranslation a b) := by
  intro z w h
  funext i j
  apply Fin.ext
  exact Int.ofNat_injective (Matrix.ext_iff.mpr h i j)

theorem graphTranslation_bounds (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (z : GraphTranslation a b) (i : Fin l) (j : Fin k) :
    0 ≤ (graphTranslation a b z i j : ℝ) ∧ (graphTranslation a b z i j : ℝ) ≤ b j / a i := by
  simp only [graphTranslation, of_apply, Int.cast_natCast]
  exact ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr (Nat.le_of_lt_succ (z i j).isLt)).trans
    (Nat.floor_le (div_pos (hb j) (ha i)).le)⟩

theorem graphTranslation_card (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (∏ j, b j)^l / (∏ i, a i)^k ≤ (Fintype.card (GraphTranslation a b) : ℝ) := by
  calc
    _ = ∏ i, ∏ j, b j / a i := by
      simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow]
    _ ≤ _ := by
      simp only [GraphTranslation, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, Nat.cast_add,
        Nat.cast_one]
      refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ =>
        (div_pos (hb j) (ha i)).le) ?_
      intro i _
      exact Finset.prod_le_prod₀ (fun j _ => (div_pos (hb j) (ha i)).le)
        fun j _ => (Nat.lt_floor_add_one _).le

theorem graphTranslation_compensation (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {H : ℝ} (h : (∏ i, a i) * (∏ j, b j) = H⁻¹) :
    (∏ j, b j)^(l+k) * H^k ≤ (Fintype.card (GraphTranslation a b) : ℝ) := by
  have hh : H = ((∏ i, a i) * (∏ j, b j))⁻¹ := by rw [h, inv_inv]
  rw [hh]
  refine Eq.trans_le ?_ (graphTranslation_card a b ha hb)
  have hn := (Finset.prod_pos (s := Finset.univ) fun j _ => hb j).ne'
  rw [pow_add, inv_pow, mul_pow, mul_inv, div_eq_mul_inv]
  field_simp

end
end Matrices
