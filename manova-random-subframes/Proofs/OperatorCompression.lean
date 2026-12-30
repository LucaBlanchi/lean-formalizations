module

public import Proofs.OperatorCfc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}

theorem reflection {V : Matrix ι J ℝ} (hv : Vᴴ * V = 1) :
    let R := (2:ℝ) • (V*Vᴴ) - 1
    Rᴴ=R ∧ R*V=V ∧ R*R=1 := by
  let R := (2:ℝ) • (V*Vᴴ) - 1
  have he : R*V=V := by
    unfold R
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,hv,
      Matrix.mul_one,two_smul,add_sub_cancel_right]
  refine ⟨by simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_one],he,?_⟩
  change R * ((2:ℝ) • (V*Vᴴ) - 1) = 1
  rw [Matrix.mul_sub,Matrix.mul_smul,←Matrix.mul_assoc,he,Matrix.mul_one]
  exact sub_sub_cancel _ _

theorem Midpoint.compress (hf : Midpoint f) {V : Matrix ι J ℝ} {y : J → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hv : Vᴴ*V=1) (hd : Vᴴ * diagonal x * V = diagonal y) :
    PosSemidef (Vᴴ * diagonal (f ∘ x) * V - diagonal (f ∘ y)) := by
  let R := (2:ℝ) • (V*Vᴴ) - 1
  let A := diagonal x
  let B := Rᴴ * A * R
  let C := (2:ℝ)⁻¹ • (A+B)
  obtain ⟨hs,he,hr⟩ := reflection hv
  change Rᴴ = R at hs
  change R*V = V at he
  change R*R = 1 at hr
  have hA : PosSemidef A := posSemidef_diagonal_iff.mpr hx
  have hB : PosSemidef B := hA.conjTranspose_mul_mul_same R
  have hC : PosSemidef C := (hA.add hB).smul (by norm_num : (0:ℝ) ≤ 2⁻¹)
  have hc : C * V = V * diagonal y := by
    rw [←hd,Matrix.mul_assoc]
    change C*V = V*(Vᴴ*(A*V))
    unfold C B
    rw [Matrix.smul_mul,Matrix.add_mul,hs,Matrix.mul_assoc _ R V,he,Matrix.mul_assoc R A]
    unfold R
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc V,Matrix.one_mul]
    module
  have hb : B * R = R * diagonal x := by
    unfold B;rw [Matrix.mul_assoc,hr,Matrix.mul_one,hs]
  have hu : cfc f B * V = R * diagonal (f ∘ x) * V := by
    rw [←matrix_pass hB.1 hb,Matrix.mul_assoc,he]
  have hh := (hf ι A B hA hB).conjTranspose_mul_mul_same V
  change PosSemidef (Vᴴ * (_+_-(2:ℝ) • cfc f C) * V) at hh
  have hw : Vᴴ * R = Vᴴ := by rw [←hs,←conjTranspose_mul,he]
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,hu,
    matrix_pass hC.1 hc,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    ←Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul,←Matrix.mul_assoc Vᴴ _ V,←Matrix.mul_assoc Vᴴ _ V,
    ←Matrix.mul_assoc Vᴴ R,hw] at hh
  unfold A at hh
  rw [diag_calc,←two_smul ℝ,←smul_sub] at hh
  simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul] using
    hh.smul (by norm_num : (0:ℝ) ≤ 2⁻¹)

end Operator

end ManovaMoments
