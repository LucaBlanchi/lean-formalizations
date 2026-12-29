module

public import Proofs.ProductMean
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

def powerMatrix (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :=
  F * diagonal (fun i => (x i:ℂ)) * Fᴴ
def powerDet (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) := (1+powerMatrix F x).det.re
def tilt (h : ℝ) (b x : ℝ≥0) := 1+h*((x:ℝ)-b)
def centred (h : ℝ) (b x : ℝ≥0) := ((x:ℝ)-b)/tilt h b x
def normalDet (h : ℝ) (b : ℝ≥0) (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :=
  powerDet F x / (∏ i, tilt h b (x i))
def powerCapacity (μ : Measure ℝ≥0) (F : Matrix κ ι ℂ) :=
  (∫ x, Real.log (powerDet F x) ∂Measure.pi (fun _ : ι => μ)) / Fintype.card ι
def powerLaw (μ : Measure ℝ≥0) (γ : ℝ) (b : ℝ≥0) :=
  γ * Real.log (1+b/γ) + ∫ x, Real.log (tilt (γ/(γ+b)) b x) ∂μ

omit [DecidableEq κ] in
theorem power_psd (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) :
    PosSemidef (powerMatrix F x) := by
  refine PosSemidef.mul_mul_conjTranspose_same ?_ _
  exact posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast (x i).2

theorem power_ge_one (F : Matrix κ ι ℂ) (x : ι → ℝ≥0) : 1 ≤ powerDet F x := by
  have he := spec_det _ (power_psd F x) 1
  simp only [Complex.ofReal_one,one_smul,one_mul] at he
  rw [powerDet,he]
  simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ : κ => (1:ℝ))
    (g:=fun i => 1+(power_psd F x).isHermitian.eigenvalues i) (fun _ _ => zero_le_one)
    (fun i _ => le_add_of_nonneg_right ((power_psd F x).eigenvalues_nonneg i))

theorem power_linear (F : Matrix κ ι ℂ) (w : ι → ℝ≥0) (i : ι) :
    ∃ c : ℝ, ∀ t : ℝ≥0, powerDet F (update w i t) =
       powerDet F (update w i 0) + t*c := by
  let Z := 1 + powerMatrix F (update w i 0)
  let v := fun j => Fᴴ i j
  let u := fun j => F j i
  have hz : PosDef Z := PosDef.one.add_posSemidef (power_psd _ _)
  let A := replicateRow Unit v * Z⁻¹ * replicateCol Unit u
  refine ⟨(Z.det*(A () ())).re,fun t => ?_⟩
  have he : diagonal (fun j => (update w i t j:ℂ)) =
      diagonal (fun j => (update w i 0 j:ℂ)) + (t:ℂ) • Matrix.single i i (1:ℂ) := by
    ext j k
    by_cases hj : j=i
    · subst j;by_cases hk : k=i
      · subst k;simp
      simp [Ne.symm hk,Matrix.single]
    simp [diagonal_apply,hj,Ne.symm hj,Matrix.single]
  have hu : F * Matrix.single i i (1:ℂ)* Fᴴ = replicateCol Unit u * replicateRow Unit v := by
    ext j k
    rw [single_entry]
    simp [Matrix.mul_apply,u,v]
  have hh : 1 + powerMatrix F (update w i t) = Z +
      replicateCol Unit ((t:ℂ) • u) * replicateRow Unit v := by
    rw [powerMatrix,he,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hu,
      ←add_assoc,show replicateCol Unit ((t:ℂ) • u) = (t:ℂ) • replicateCol Unit u by rfl,Matrix.smul_mul]
    rfl
  rw [powerDet,hh,det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hz.det_pos.ne'),
    show replicateCol Unit ((t:ℂ) • u) = (t:ℂ) • replicateCol Unit u by rfl,Matrix.mul_smul,
    Matrix.det_eq_elem_of_subsingleton _ (),Matrix.add_apply,one_apply_eq,Matrix.smul_apply,smul_eq_mul]
  change (Z.det*(1+(t:ℂ)*A () ())).re = (Z.det).re + _ * _
  rw [mul_add,mul_one,mul_left_comm,Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem tilt_pos (hh : 0 < h) (hhb : h*b < 1) (x : ℝ≥0) : 0 < tilt h b x := by
  unfold tilt
  nlinarith [mul_nonneg hh.le (show 0 ≤ (x:ℝ) from x.2)]

theorem normal_interpolate (F : Matrix κ ι ℂ) (w : ι → ℝ≥0) (i : ι)
    (hh : 0 < h) (hb : 0 < b) (hhb : h*b < 1) (x : ℝ≥0) :
    normalDet h b F (update w i x) = normalDet h b F (update w i b) +
      (-(1-h*b)/b * centred h b x) *
       (normalDet h b F (update w i 0) - normalDet h b F (update w i b)) := by
  obtain ⟨c,hc⟩ := power_linear F w i
  let y := ∏ j ∈ univ.erase i, tilt h b (w j)
  have hy : 0 < y := prod_pos fun j _ => tilt_pos hh hhb _
  have ht (t : ℝ≥0) : normalDet h b F (update w i t) =
       (powerDet F (update w i 0)+t*c) / (tilt h b t*y) := by
    rw [normalDet,hc,← mul_prod_erase _ _ (mem_univ i),update_self]
    congr 2
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [ht,ht,ht,centred]
  have hx := tilt_pos hh hhb x
  have hb' : (0:ℝ) < b := hb
  simp only [tilt,NNReal.coe_zero,zero_mul,add_zero,sub_self,mul_zero,zero_sub,mul_neg,
    ← sub_eq_add_neg,one_mul] at hx ⊢
  have hn : 0 < 1-h*b := by linarith
  field_simp
  ring
end ManovaMoments
