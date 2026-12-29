module

public import Proofs.ShiftFrame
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
theorem power_delta (F : Matrix κ ι ℂ) (v : Bits ι) (a c : ℝ≥0) :
    powerMatrix F (twoPower a c v) =
       powerMatrix F (fun _ => a)+(((c:ℝ)-a:ℝ):ℂ) • signal F v := by
  have he : diagonal (fun j => (twoPower a c v j:ℂ)) =
      diagonal (fun _ : ι => (a:ℂ)) + (((c:ℝ)-a:ℝ):ℂ) • mask 0 v := by
    unfold mask
    rw [←diagonal_smul,diagonal_add]
    congr 1;funext i
    cases hv : v i <;> simp [hv,twoPower,bit]
  rw [powerMatrix,he,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    powerMatrix,signal,ridge_product]

theorem shift_det (F : Matrix κ ι ℂ) (v : Bits ι) {a c : ℝ≥0} {D s : ℝ}
    (L : Mat κ) (hl : Lᴴ*L = (D:ℂ) • powerW F (fun _ => a))
    (hs : s*D=(c:ℝ)-a) :
    powerDet F (twoPower a c v) = powerDet F (fun _ => a) *
      (1+(s:ℂ) • signal (L*F) v).det.re := by
  let A := 1+powerMatrix F (fun _ => a)
  have he : 1+powerMatrix F (twoPower a c v) =
      A * (1+Lᴴ*((s:ℂ) • (L*signal F v))) := by
    rw [power_delta,←hs,Complex.ofReal_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.mul_smul,←Matrix.mul_assoc Lᴴ,hl,Matrix.smul_mul,smul_smul,
      Matrix.mul_smul,←Matrix.mul_assoc,show A*powerW F (fun _ => a)=1 from powerW_left _ _,
      Matrix.one_mul,←add_assoc]
  have hv : ((s:ℂ) • (L*signal F v))*Lᴴ = (s:ℂ) • signal (L*F) v := by
    rw [Matrix.smul_mul,signal,signal,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hi : A.det.im = 0 :=
    (Complex.nonneg_iff.mp (PosDef.one.add_posSemidef (power_psd F (fun _ => a))).det_pos.le).2.symm
  rw [powerDet,he,det_mul,det_one_add_mul_comm Lᴴ,hv,Complex.mul_re,hi,zero_mul,sub_zero]
  rfl

theorem shift_log (F : Matrix κ ι ℂ) (v : Bits ι) {a c r : ℝ≥0} {D : ℝ}
    (L : Mat κ) (hl : Lᴴ*L = (D:ℂ) • powerW F (fun _ => a))
    (hd : 1+a/γ ≤ D) (hg : 0 < γ) (hr : (c:ℝ)-a=(1+a/γ)*r) :
    Real.log (powerDet F (twoPower a c v)) ≤ Real.log (powerDet F (fun _ => a)) +
      Real.log (powerDet (L*F) (twoPower 0 r v)) := by
  let s := ((c:ℝ)-a)/D
  have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hs : s*D=(c:ℝ)-a := div_mul_cancel₀ _ hd0.ne'
  have hs0 : 0 ≤ s := by unfold s;rw [hr];positivity
  have hsr : s ≤ r := by
    apply le_of_mul_le_mul_right _ hd0
    rw [hs,hr,mul_comm]
    exact mul_le_mul_of_nonneg_left hd r.2
  have hS := signal_psd (L*F) v
  let d := hS.isHermitian.eigenvalues
  have hx (i) : 0 < 1+s*d i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs0 (hS.eigenvalues_nonneg i))
  have ho : (0:ℝ) < powerDet F (fun _ => a) := zero_lt_one.trans_le (power_ge_one _ _)
  rw [shift_det F v L hl hs,two_log_power,logPower,spec_det _ hS,spec_det _ hS,
    Real.log_mul ho.ne' (prod_pos (fun i _ => hx i)).ne']
  refine add_le_add_right (Real.log_le_log (prod_pos (fun i _ => hx i)) ?_) _
  exact prod_le_prod₀ (fun i _ => (hx i).le) fun i _ =>
    add_le_add_right (mul_le_mul_of_nonneg_right hsr (hS.eigenvalues_nonneg i)) _

end ManovaMoments
