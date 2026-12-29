module

public import Proofs.EnergyTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ ρ : ℝ}

def rowProjection (F : Matrix κ ι ℂ) := Fᴴ * (F*Fᴴ)⁻¹ * F

theorem scalar_rotate (U : Mat κ) (hu : U*Uᴴ = 1) :
    rotateDiag U (fun _ => 1) = 1 := by simp [rotateDiag,hu]

theorem rotate_sub_scale (U : Mat κ) (c : κ → ℝ) (u v : ℝ) (hu : U*Uᴴ = 1) :
    (u:ℂ) • rotateDiag U c - (v:ℂ) • (1:Mat κ) =
      rotateDiag U (fun i => u*c i-v) := by
  rw [←scalar_rotate U hu]
  rw [rotateDiag,rotateDiag,rotateDiag,←Matrix.smul_mul (u:ℂ),←Matrix.smul_mul (v:ℂ),←Matrix.sub_mul,←Matrix.mul_smul,←Matrix.mul_smul,←Matrix.mul_sub]
  simp only [
    ←diagonal_smul,diagonal_sub,Pi.smul_def,Complex.ofReal_one,smul_eq_mul,mul_one,Complex.ofReal_sub,
    Complex.ofReal_mul]

theorem polar_eq {x : ℝ} (hg : 0 < γ) (hr : 0 < ρ) (hx : 0 < x) :
    (Real.sqrt (ρ/γ) * (Real.sqrt x)⁻¹ - Real.sqrt ρ) * x *
      (Real.sqrt (ρ/γ) * (Real.sqrt x)⁻¹ - Real.sqrt ρ) =
      ρ/γ * (Real.sqrt (γ*x)-1)^2 := by
  have he : Real.sqrt (ρ/γ)*Real.sqrt γ=Real.sqrt ρ := by
    rw [←Real.sqrt_mul (by positivity),div_mul_cancel₀ _ hg.ne']
  have hu : 0 < Real.sqrt x := by positivity
  calc
    _ = ((Real.sqrt (ρ/γ)*(Real.sqrt x)⁻¹ - Real.sqrt ρ)*Real.sqrt x)^2 := by
      rw [mul_pow,Real.sq_sqrt hx.le];ring
    _ = (Real.sqrt (ρ/γ)*(1-Real.sqrt (γ*x)))^2 := by
      rw [sub_mul,mul_assoc,inv_mul_cancel₀ hu.ne',mul_one,Real.sqrt_mul hg.le,←he]
      ring
    _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity),sub_sq_comm]

omit [DecidableEq ι] in
theorem polar (F : Matrix κ ι ℂ) (h : PosDef (F*Fᴴ)) (hg : 0 < γ) (hr : 0 < ρ) :
    ∃ Z : Matrix κ ι ℂ, Z*Zᴴ = 1 ∧ Zᴴ*Z=rowProjection F ∧
      sqm (((Real.sqrt (ρ/γ):ℝ):ℂ) • Z - ((Real.sqrt ρ:ℝ):ℂ) • F) = ρ/γ * deviation γ F := by
  let U := (h.isHermitian.eigenvectorUnitary : Mat κ)
  have hu : U*Uᴴ = 1 := h.isHermitian.eigenvectorUnitary.2.2
  have he : F*Fᴴ = rotateDiag U (lambdas F) := by
    exact h.isHermitian.spectral_theorem
  let c (i : κ) := (Real.sqrt (lambdas F i))⁻¹
  let R := rotateDiag U c
  have hz (i : κ) : lambdas F i*c i*c i = 1 := by
    have hl : 0 < lambdas F i := h.eigenvalues_pos i
    unfold c
    rw [mul_assoc,←mul_inv,Real.mul_self_sqrt hl.le,mul_inv_cancel₀ hl.ne']
  have hR : Rᴴ = R := (rotate_star U c).eq
  refine ⟨R*F,?_,?_,?_⟩
  · rw [conjTranspose_mul,hR,←Matrix.mul_assoc,Matrix.mul_assoc R F,he]
    unfold R
    rw [rotate_mul U hu,rotate_mul U hu,show (fun i => c i*lambdas F i*c i) = (fun _ => 1) by
      funext i; rw [mul_comm (c i),hz],scalar_rotate U hu]
  · have hh : (F*Fᴴ)⁻¹ = R*R := by
      apply Matrix.inv_eq_right_inv
      unfold R
      rw [he,←Matrix.mul_assoc,rotate_mul U hu,rotate_mul U hu,funext hz,scalar_rotate U hu]
    rw [rowProjection,hh,conjTranspose_mul,hR]
    simp only [Matrix.mul_assoc]
  let d (i : κ) := Real.sqrt (ρ/γ)*c i - Real.sqrt ρ
  have eq : ((Real.sqrt (ρ/γ):ℝ):ℂ) • (R*F) - ((Real.sqrt ρ:ℝ):ℂ) • F =
      rotateDiag U d * F := by
    unfold d
    rw [←rotate_sub_scale _ _ _ _ hu,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul]
  rw [eq,sqm,rt,trace_mul_comm,conjTranspose_mul,(rotate_star U d).eq,←Matrix.mul_assoc,
    Matrix.mul_assoc _ F,he,rotate_mul U hu,rotate_mul U hu]
  rw [←rt,rotate_zero U _ hu,deviation,Finset.mul_sum]
  exact sum_congr rfl fun i _ => polar_eq hg hr (show 0 < lambdas F i from h.eigenvalues_pos i)

end ManovaMoments
