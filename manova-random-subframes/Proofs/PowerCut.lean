module

public import Proofs.PowerSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

open MeasureTheory
open scoped NNReal
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s γ δ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}

theorem power_order (F : Matrix κ ι ℂ) {x y : ι → ℝ≥0} (h : x ≤ y) :
    rt (powerW F y) ≤ rt (powerW F x) := by
  let W := powerW F x
  let V := powerW F y
  let A := 1 + powerMatrix F x
  let B := 1 + powerMatrix F y
  have hw : W*A = 1 := powerW_right F x
  have hw' : A*W = 1 := powerW_left F x
  have hv : V*B = 1 := powerW_right F y
  have hp : PosSemidef (B-A) := by
    unfold B A powerMatrix
    rw [add_sub_add_left_eq_sub,←Matrix.sub_mul,←Matrix.mul_sub,diagonal_sub]
    refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.mpr ?_) _
    intro i
    rw [sub_nonneg]; exact_mod_cast h i
  have hd : (W-V)ᴴ = W-V := by
    rw [conjTranspose_sub,(powerW_psd F x).isHermitian.eq,(powerW_psd F y).isHermitian.eq]
  have he : PosSemidef (W-V) := by
    have hh := ((PosDef.one.add_posSemidef (power_psd F x)).posSemidef.mul_mul_conjTranspose_same
      (W-V)).add (hp.mul_mul_conjTranspose_same V)
    change PosSemidef ((W-V)*A*(W-V)ᴴ + V*(B-A)*Vᴴ) at hh
    rw [hd,(powerW_psd F y).isHermitian.eq,Matrix.sub_mul,hw,Matrix.mul_sub V,hv,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc V,hw',Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul] at hh
    convert hh using 1
    abel
  have hh := (Complex.nonneg_iff.mp he.trace_nonneg).1
  rw [trace_sub,Complex.sub_re,sub_nonneg] at hh
  exact hh

def capPower (R x : ℝ≥0) := min x R

theorem cap_meas (R : ℝ≥0) : Measurable (capPower R) := by unfold capPower;fun_prop

theorem cap_error (R : ℝ≥0) (F : Matrix κ ι ℂ) :
    powerError μ γ F ≤ powerError (μ.map (capPower R)) γ F := by
  let ν := μ.map (capPower R)
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply (cap_meas R) MeasurableSet.univ];simp⟩
  let Y := fun (x : ι → ℝ≥0) (i : ι) => capPower R (x i)
  have hm : Measurable Y := Measurable.of_eval fun i => (cap_meas R).comp (measurable_pi_apply i)
  have he : (Measure.pi (fun _ : ι => μ)).map Y = Measure.pi (fun _ : ι => ν) :=
    Measure.pi_map_pi (μ:=fun _ : ι => μ) (f:=fun _ => capPower R)
      (fun _ => (cap_meas R).aemeasurable)
  have hi := power_trace_integrable (μ:=ν) F
  rw [←he] at hi
  unfold powerError
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  change _ ≤ ∫ x, rt (powerW F x) ∂Measure.pi (fun _ : ι => ν)
  rw [←he,integral_map hm.aemeasurable hi.aestronglyMeasurable]
  exact integral_mono (power_trace_integrable F) (hi.comp_measurable hm)
    (fun x => power_order F (show Y x ≤ x from fun i => min_le_left _ _))

end ManovaMoments
