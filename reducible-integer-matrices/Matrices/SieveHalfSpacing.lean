module

public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

namespace Matrices

open Finset

variable {ι : Type*} {H : ℕ} {x : ι → ℝ}

/-- The frequencies are separated modulo 1 at scale 1/H. -/
def SieveSeparated (H : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ z : ℤ, 1 ≤ |(H:ℝ) * (x i - x j + z)|

lemma SieveSeparated.neg (h : SieveSeparated H x) :
    SieveSeparated H (fun i => -x i) := by
  intro i j hij z
  simpa only [neg_sub_neg] using h j i hij.symm z

lemma SieveSeparated.fract (h : SieveSeparated H x) {i j : ι} (hij : i ≠ j) :
    1 ≤ (H:ℝ) * Int.fract (x i - x j) := by
  have hh := h i j hij (-⌊x i - x j⌋)
  rw [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract, abs_of_nonneg
    (mul_nonneg (by positivity) (Int.fract_nonneg _))] at hh
  exact hh

lemma SieveSeparated.label_inj (h : SieveSeparated H x) (i : ι) :
    Function.Injective (fun j => ⌊(H:ℝ) * Int.fract (x i - x j)⌋₊) := by
  intro j k he
  by_contra hjk
  let f (a : ι) := (H:ℝ) * Int.fract (x i - x a)
  have hlo (a : ι) := Nat.floor_le (show 0 ≤ f a from
    mul_nonneg (by positivity) (Int.fract_nonneg _))
  have hhi (a : ι) := Nat.lt_floor_add_one (f a)
  change ⌊f j⌋₊ = ⌊f k⌋₊ at he
  have hj := hlo j
  have hj' := hhi j
  rw [he] at hj hj'
  have sep := h j k hjk (⌊x i - x j⌋ - ⌊x i - x k⌋)
  rw [Int.cast_sub, show (H:ℝ) * (x j - x k + (↑⌊x i - x j⌋ - ↑⌊x i - x k⌋)) =
    f k - f j by unfold f Int.fract; ring] at sep
  exact not_lt.mpr sep (abs_lt.mpr ⟨by linarith [hhi k, hlo k], by linarith [hhi k, hlo k]⟩)

lemma SieveSeparated.sum_inv [Fintype ι] [DecidableEq ι] (h : SieveSeparated H x)
    (i : ι) :
    ∑ j ∈ univ.erase i, (Int.fract (x i - x j))⁻¹ ≤ H * (1 + Real.log H) := by
  let f (j : ι) := ⌊(H:ℝ) * Int.fract (x i - x j)⌋₊
  have hlo {j : ι} (hj : j ∈ univ.erase i) : 1 ≤ f j :=
    (Nat.one_le_floor_iff _).mpr (h.fract (mem_erase.mp hj).1.symm)
  have hsub : (univ.erase i).image f ⊆ Icc 1 H := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    refine mem_Icc.mpr ⟨hlo hj, Nat.floor_le_of_le ?_⟩
    exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
  calc
    _ ≤ ∑ j ∈ univ.erase i, (H:ℝ) * (f j : ℝ)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      have hfj : 0 < (f j : ℝ) := by exact_mod_cast Nat.lt_of_succ_le (hlo hj)
      have hd := h.fract (mem_erase.mp hj).1.symm
      have hpos : 0 < Int.fract (x i - x j) := pos_of_mul_pos_right
        (lt_of_lt_of_le zero_lt_one hd) (by positivity)
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hpos hfj, one_mul]
      exact Nat.floor_le (by positivity)
    _ = H * ∑ k ∈ (univ.erase i).image f, (k:ℝ)⁻¹ := by
      rw [sum_image (h.label_inj i).injOn, mul_sum]
    _ ≤ H * ∑ k ∈ Icc 1 H, (k:ℝ)⁻¹ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log H) (by positivity)
end Matrices
