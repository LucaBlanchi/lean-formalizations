module

public import OdlyzkoPoonen.Probability.SelectedBitWeights
public import OdlyzkoPoonen.Probability.FiniteEvents
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Quantum
open OdlyzkoPoonen
open scoped BigOperators Classical

def fairSign (b : Bool) : ℝ := if b then -1 else 1
@[simp] theorem fairSign_false : fairSign false = 1 := rfl
@[simp] theorem fairSign_true : fairSign true = -1 := rfl
@[simp] theorem fairSign_sq (b : Bool) : fairSign b ^ 2 = 1 := by cases b <;> norm_num [fairSign]

/-- Factorization of expectation on the actual finite product space. -/
theorem product_uniformAverage {ι β : Type*} [Fintype ι] [Fintype β]
    (f : ι → β → ℝ) :
    uniformAverage (fun w : ι → β => ∏ i, f i (w i)) =
      ∏ i, uniformAverage (f i) := by
  have hs := Finset.sum_prod_piFinset (ι := ι) (Finset.univ : Finset β) f
  rw [Fintype.piFinset_univ] at hs
  simp only [uniformAverage, hs, Finset.prod_div_distrib, Fintype.card_pi,
    Nat.cast_prod]

def fairSignSum {ι : Type*} [Fintype ι] (w : ι → Bool) : ℝ := ∑ i, fairSign (w i)

theorem fairSignSum_mgf {ι : Type*} [Fintype ι] (u : ℝ) :
    uniformAverage (fun w : ι → Bool => Real.exp (u * fairSignSum w)) =
      Real.cosh u ^ Fintype.card ι := by
  have he (w : ι → Bool) : Real.exp (u*fairSignSum w) =
      ∏ i, Real.exp (u*fairSign (w i)) := by
    rw [fairSignSum, Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  rw [product_uniformAverage (fun (_i : ι) (b : Bool) => Real.exp (u*fairSign b))]
  have hb : uniformAverage (fun b : Bool => Real.exp (u*fairSign b)) = Real.cosh u := by
    simp [uniformAverage, Real.cosh_eq, add_comm]
  simp_rw [hb]
  simp

theorem fairSignSum_mgf_bound {ι : Type*} [Fintype ι] (u : ℝ) :
    uniformAverage (fun w : ι → Bool => Real.exp (u*fairSignSum w)) ≤
      Real.exp ((Fintype.card ι:ℝ)*u^2/2) := by
  rw [fairSignSum_mgf]
  calc
    _ ≤ Real.exp (u^2/2)^Fintype.card ι :=
      pow_le_pow_left₀ (Real.cosh_pos u).le (Real.cosh_le_exp_half_sq u) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Chernoff's argument on a finite sample space. -/
theorem gaussian_chernoff {α : Type*} [Fintype α] (X : α → ℝ)
    {v : ℝ} (hv : 0<v)
    (hmgf : ∀ u : ℝ, uniformAverage (fun a => Real.exp (u*X a)) ≤ Real.exp (v*u^2/2))
    {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun a => t≤X a) ≤ Real.exp (-t^2/(2*v)) := by
  let u := t/v
  have hu : 0≤u := div_nonneg ht hv.le
  rw [uniformProbability_eq_average_indicator]
  calc
    _ ≤ uniformAverage (fun a => Real.exp (u*X a)*Real.exp (-u*t)) := by
      apply uniformAverage_mono
      intro a
      split_ifs with h
      · rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith [mul_le_mul_of_nonneg_left h hu]
      · positivity
    _ = uniformAverage (fun a => Real.exp (u*X a))*Real.exp (-u*t) :=
      uniformAverage_mul_right _ _
    _ ≤ Real.exp (v*u^2/2)*Real.exp (-u*t) :=
      mul_le_mul_of_nonneg_right (hmgf u) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [u]; field_simp <;> ring

theorem gaussian_chernoff_abs {α : Type*} [Fintype α] (X : α → ℝ)
    {v : ℝ} (hv : 0<v)
    (hmgf : ∀ u : ℝ, uniformAverage (fun a => Real.exp (u*X a)) ≤ Real.exp (v*u^2/2))
    {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun a => t≤|X a|) ≤ 2*Real.exp (-t^2/(2*v)) := by
  have hp := gaussian_chernoff X hv hmgf ht
  have hn := gaussian_chernoff (fun a => -X a) hv
    (by intro u; simpa only [mul_neg, neg_mul, neg_sq] using hmgf (-u)) ht
  simp_rw [le_abs]
  apply (uniformProbability_or_le_add _ _).trans
  linarith

theorem fairSignSum_abs_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun w : ι → Bool => t≤|fairSignSum w|) ≤
      2*Real.exp (-t^2/(2*(Fintype.card ι:ℝ))) :=
  gaussian_chernoff_abs _ (by exact_mod_cast Fintype.card_pos) fairSignSum_mgf_bound ht

/-- Sum of products of independent fair signs on disjoint pairs. -/
def pairedSignSum {ι : Type*} [Fintype ι] (w : ι → Bool × Bool) : ℝ :=
  ∑ i, fairSign (w i).1 * fairSign (w i).2

theorem pairedSignSum_mgf {ι : Type*} [Fintype ι] (u : ℝ) :
    uniformAverage (fun w : ι → Bool × Bool => Real.exp (u*pairedSignSum w)) =
      Real.cosh u ^ Fintype.card ι := by
  have he (w : ι → Bool × Bool) : Real.exp (u*pairedSignSum w) =
      ∏ i, Real.exp (u*(fairSign (w i).1*fairSign (w i).2)) := by
    rw [pairedSignSum, Finset.mul_sum, Real.exp_sum]
  simp_rw [he]
  rw [product_uniformAverage (fun (_i : ι) (b : Bool × Bool) => Real.exp (u*(fairSign b.1*fairSign b.2)))]
  have hb : uniformAverage (fun b : Bool × Bool =>
      Real.exp (u*(fairSign b.1*fairSign b.2))) = Real.cosh u := by
    simp [uniformAverage, Fintype.sum_prod_type, Real.cosh_eq]
    ring
  simp_rw [hb]
  simp

theorem pairedSignSum_mgf_bound {ι : Type*} [Fintype ι] (u : ℝ) :
    uniformAverage (fun w : ι → Bool × Bool => Real.exp (u*pairedSignSum w)) ≤
      Real.exp ((Fintype.card ι:ℝ)*u^2/2) := by
  rw [pairedSignSum_mgf]
  calc
    _ ≤ Real.exp (u^2/2)^Fintype.card ι :=
      pow_le_pow_left₀ (Real.cosh_pos u).le (Real.cosh_le_exp_half_sq u) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem pairedSignAverage_abs_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ℝ} (ht : 0≤t) :
    uniformProbability (fun w : ι → Bool × Bool =>
      t≤|pairedSignSum w / (Fintype.card ι:ℝ)|) ≤
      2*Real.exp (-(Fintype.card ι:ℝ)*t^2/2) := by
  have hm : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := gaussian_chernoff_abs (@pairedSignSum ι _) hm pairedSignSum_mgf_bound
    (mul_nonneg hm.le ht)
  have he : (fun w : ι → Bool × Bool => t≤|pairedSignSum w / (Fintype.card ι:ℝ)|) =
      (fun w => (Fintype.card ι:ℝ)*t≤|pairedSignSum w|) := by
    funext w
    rw [abs_div, abs_of_pos hm, le_div_iff₀ hm, mul_comm]
  rw [he]
  convert h using 1 <;> field_simp <;> ring

#print axioms pairedSignAverage_abs_tail
end AiMath.Quantum
