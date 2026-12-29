module

public import Proofs.Characteristic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {p u e s : ℝ}

def evolve (P : Mat ι) (s u e : ℝ) (b : Bits ι) :=
  -((slopeU s u e:ℝ):ℂ) • (Y P u b * mask 0 b * Y P u b)

theorem inv_deriv (f : ℝ → Mat ι) (g : Mat ι)
    (h : HasDerivAt f g s) (h' : IsUnit (f s)) :
    HasDerivAt (fun x => (f x)⁻¹) (-((f s)⁻¹ * g * (f s)⁻¹)) s := by
  have ha := (hasFDerivAt_ringInverse (𝕜:=ℝ) h'.unit).comp_hasDerivAt s h
  simpa only [Function.comp_def,_root_.neg_apply,ContinuousLinearMap.mulLeftRight_apply,
    Matrix.coe_units_inv,IsUnit.unit_spec,←Matrix.nonsing_inv_eq_ringInverse] using ha

theorem Projection.evolve_y (h : Projection P) (hs : s ≤ p) (hr : Strand p u e) (b : Bits ι) :
    HasDerivAt (fun x => Y P (runU p u e x) b)
      (evolve P s (runU p u e s) (runE p u e s) b) s := by
  have ht := ((hr.u_deriv hs).ofReal_comp.smul_const (P*mask 0 b*P)).const_add (1:Mat ι)
  have hc := inv_deriv (fun x => fix P (runU p u e x) b) _ ht
    (h.fix_pos (hr.u_range hs).1.le b).isUnit
  have hk := (hc.const_mul P).mul_const P
  simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] at hk
  simpa only [evolve,Y,neg_smul,Matrix.mul_assoc] using hk

theorem Projection.evolve_entry (h : Projection P) (hs : s ≤ p) (hr : Strand p u e)
    (b : Bits ι) (i j : ι) :
    HasDerivAt (fun x => Y P (runU p u e x) b i j)
      (evolve P s (runU p u e s) (runE p u e s) b i j) s := by
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt s (h.evolve_y hs hr b)

end ManovaMoments
