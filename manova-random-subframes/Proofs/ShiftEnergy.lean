module

public import Proofs.PowerPair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

omit [Fintype κ] [DecidableEq κ] in
theorem power_const (F : Matrix κ ι ℂ) (a : ℝ≥0) :
    powerMatrix F (fun _ => a) = (a:ℂ) • (F * Fᴴ) := by
  have hd : diagonal (fun _ : ι => (a:ℂ)) = (a:ℂ) • (1:Mat ι) := by
    ext i j;by_cases hij : i = j <;> simp [hij,one_apply]
  rw [powerMatrix,hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

theorem shift_tangent {d a : ℝ} (hd : 0 ≤ d) (hg : 0 < γ) (ha : 0 < a) :
    (1+a/γ)^2 * (d/(1+a*d)) ≤ d+a/γ^2 := by
  have h1 : 0 < 1+a*d := by positivity
  field_simp
  linarith only [mul_nonneg ha.le (sq_nonneg (γ*d-1))]

theorem shift_size [Nonempty κ] (F : Matrix κ ι ℂ) (hf : PosDef (F*Fᴴ))
    (hg : 0 < γ) {a : ℝ≥0} (ha : 0 < a)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι)
    (he : rt (Fᴴ * F) = Fintype.card ι) :
    let T := rt (powerW F (fun _ => a) * (F*Fᴴ))
    0 < T ∧ (1+a/γ)*T ≤ Fintype.card ι := by
  let W := powerW F (fun _ => a)
  let d := lambdas F
  have ha' : (0:ℝ) < a := ha
  have hd (i) : 0 < d i := hf.eigenvalues_pos i
  have hr : rt (W*(F*Fᴴ)) = ∑ i, d i/(1+a*d i) := by
    have hh := powerW_right F (fun _ => a)
    rw [power_const,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at hh
    have ht := congrArg rt hh
    rw [rt_add,rt_smul] at ht
    have hw : rt (powerW F (fun _ => a)) = ∑ i, (1+a*d i)⁻¹ := by
      rw [powerW,power_const];exact spec_inv _ hf.posSemidef _ ha'.le
    rw [hw,show rt (1:Mat κ) = ∑ _ : κ, (1:ℝ) by simp [rt]] at ht
    apply mul_left_cancel₀ ha'.ne'
    rw [Finset.mul_sum]
    refine (eq_sub_of_add_eq' ht).trans ?_
    rw [←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := hd i
    field_simp;ring
  change 0 < rt (W*(F*Fᴴ)) ∧ (1+a/γ)*rt (W*(F*Fᴴ)) ≤ _
  rw [hr]
  constructor
  · exact sum_pos (fun i _ => div_pos (hd i) (by have := hd i;positivity)) univ_nonempty
  have hs := sum_le_sum (s:=univ) (fun i _ => shift_tangent (hd i).le hg ha')
  rw [←Finset.mul_sum,sum_add_distrib,show ∑ i, d i = Fintype.card ι from (spectrum_sum F).trans he,
    sum_const,card_univ,nsmul_eq_mul,hγ] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 1+a/γ by positivity)
  rw [←mul_assoc,←pow_two]
  exact hs.trans_eq (by field_simp)

end ManovaMoments
