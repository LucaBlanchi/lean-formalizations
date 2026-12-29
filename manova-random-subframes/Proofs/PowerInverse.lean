module

public import Proofs.IntegrateOne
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

def powerW (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) := (1+powerMatrix F x)⁻¹
def powerError (μ : Measure ℝ≥0) (γ : ℝ) (F : Matrix κ ι ℂ) :=
  1-γ + (∫ x, rt (powerW F x) ∂Measure.pi (fun _ : ι => μ)) / Fintype.card ι
def powerDiag (F : Matrix κ ι ℂ) (i : ι) (x : ι → ℝ≥0) :=
  val F (powerW F x) F i

theorem powerW_psd (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) : PosSemidef (powerW F x) :=
  (PosDef.one.add_posSemidef (power_psd F x)).inv.posSemidef

theorem powerW_right (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :
    powerW F x * (1+powerMatrix F x) = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (PosDef.one.add_posSemidef (power_psd F x)).det_pos.ne')

theorem powerW_left (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :
    (1+powerMatrix F x)*powerW F x = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (PosDef.one.add_posSemidef (power_psd F x)).det_pos.ne')

theorem powerW_cont (F : Matrix κ ι ℂ) : Continuous (powerW F) := by
  have hc : Continuous (fun x : ι → ℝ≥0 => 1+powerMatrix F x) := by
    refine continuous_const.add ((continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
      continuous_const)
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (continuous_apply i))
  refine continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_matrix_inv (1+powerMatrix F x) ?_).comp (f:=fun x => 1+powerMatrix F x) hc.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (PosDef.one.add_posSemidef (power_psd F x)).det_pos.ne'

theorem powerDiag_cont (F : Matrix κ ι ℂ) (i : ι) : Continuous (powerDiag F i) :=
  Complex.continuous_re.comp
    (((continuous_const.matrix_mul (powerW_cont F)).matrix_mul continuous_const).matrix_elem i i)

theorem power_jump (F : Matrix κ ι ℂ) (w : ι → ℝ≥0) (i : ι) (x : ℝ≥0) :
    powerDiag F i (update w i x) =
      powerDiag F i (update w i 0) * response (powerDiag F i (update w i 0)) x := by
  let z := update w i 0
  let y := update w i x
  have hd : diagonal (fun j => (y j:ℂ)) - diagonal (fun j => (z j:ℂ)) =
      (x:ℂ) • Matrix.single i i (1:ℂ) := by
    ext j k
    by_cases hj : j=i
    · subst j;by_cases hk : k=i
      · subst k;simp [y,z]
      simp [Ne.symm hk,Matrix.single,y,z]
    simp [diagonal_apply,hj,Ne.symm hj,Matrix.single,y,z]
  have hw : powerW F z - powerW F y = (x:ℂ) • (powerW F z *
      (F * Matrix.single i i (1:ℂ) * Fᴴ) * powerW F y) := by
    have hh : (x:ℂ) • (F * Matrix.single i i (1:ℂ) * Fᴴ) =
        (1+powerMatrix F y)-(1+powerMatrix F z) := by
      rw [←Matrix.smul_mul,←Matrix.mul_smul,←hd,Matrix.mul_sub,Matrix.sub_mul,
        powerMatrix,powerMatrix,add_sub_add_left_eq_sub]
    rw [←Matrix.smul_mul,←Matrix.mul_smul,hh,Matrix.mul_sub,Matrix.sub_mul,powerW_right,
      Matrix.mul_assoc _ (1+powerMatrix _ _),powerW_left,Matrix.mul_one,Matrix.one_mul]
  have hc : coord F (powerW F z) F i - coord F (powerW F y) F i =
      (x:ℂ)*(coord F (powerW F z) F i * coord F (powerW F y) F i) := by
    unfold coord
    rw [←Matrix.sub_apply,←Matrix.sub_mul,←Matrix.mul_sub,hw,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_apply,smul_eq_mul,
      ←single_entry]
    simp only [Matrix.mul_assoc]
  rw [coord_re (powerW_psd F z),coord_re (powerW_psd F y)] at hc
  have hs : powerDiag F i z - powerDiag F i y = (x:ℝ)*(powerDiag F i z * powerDiag F i y) := by
    simpa [powerDiag] using congrArg Complex.re hc
  have ht : 0 ≤ powerDiag F i z := val_pos (powerW_psd _ _) _ _
  change powerDiag F i y = powerDiag F i z * response (powerDiag F i z) x
  rw [response]
  have hx : 0 ≤ (x:ℝ) := x.2
  field_simp
  linarith

end ManovaMoments
