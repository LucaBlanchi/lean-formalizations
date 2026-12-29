module

public import Proofs.PowerRigidity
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

theorem power_leverage (F : Matrix κ ι ℂ) (i : ι) (x : ι → ℝ≥0) :
    powerDiag F i x ≤ val F 1 F i := by
  let W := powerW F x
  have hw : Wᴴ=W := (powerW_psd _ _).isHermitian.eq
  have ht : W*powerMatrix F x = 1-W := by
    have hh := powerW_right F x
    rw [Matrix.mul_add,Matrix.mul_one] at hh
    exact eq_sub_of_add_eq' hh
  have he : PosSemidef (1-W) := by
    have hh := ((power_psd F x).mul_mul_conjTranspose_same W).add
      (posSemidef_self_mul_conjTranspose (1-W))
    rw [conjTranspose_sub,conjTranspose_one,hw,ht,←Matrix.mul_add,add_sub_cancel,Matrix.mul_one] at hh
    exact hh
  have h := val_pos he F i
  simp only [val,coord,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply,Complex.sub_re] at h
  exact sub_nonneg.mp h

theorem power_update (F : Matrix κ ι ℂ) (w : ι → ℝ≥0) (i : ι) :
    let z := update w i 0
    ∀ t : ℝ≥0, powerDet F (update w i t) =
       powerDet F z * (1+t*powerDiag F i z) := by
  let Z := 1 + powerMatrix F (update w i 0)
  let v := fun j => Fᴴ i j
  let u := fun j => F j i
  have hz : PosDef Z := PosDef.one.add_posSemidef (power_psd _ _)
  let A := replicateRow Unit v * Z⁻¹ * replicateCol Unit u
  intro z t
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
  change (Z.det*(1+(t:ℂ)*A () ())).re = (Z.det).re * (1+t*powerDiag F i z)
  have hi : Z.det.im=0 := (Complex.nonneg_iff.mp hz.det_pos.le).2.symm
  have he : A () () = coord F (powerW F z) F i := by
    simp [A,Matrix.mul_apply,coord,powerW,z,v,u,Z]
  rw [he,coord_re (powerW_psd F z),Complex.mul_re,hi]
  simp [powerDiag]

end ManovaMoments
