module

public import Proofs.NoiseSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem welch {P : Mat κ} (h : Projection P) (A : Matrix κ ι ℂ)
    (ha : P*A=A) (hm : 0 < rt P) :
    rt (Aᴴ*A)^2 / rt P ≤ fro (Aᴴ*A) := by
  let B := A*Aᴴ
  have he : Bᴴ=B := by simp [B]
  have hp : P*B=B := by unfold B; rw [←Matrix.mul_assoc,ha]
  have hp' : B*P=B := by
    have hh := congrArg Matrix.conjTranspose hp
    rwa [conjTranspose_mul,h.star,he] at hh
  have ht : rt B=rt (Aᴴ*A) := by unfold B; rw [rt,trace_mul_comm];rfl
  have hh : rt (B*B) = fro (Aᴴ*A) := by
    unfold B
    rw [fro_to_rt,conjTranspose_mul,conjTranspose_conjTranspose,rt,Matrix.mul_assoc,
      trace_mul_comm]
    simp only [rt,Matrix.mul_assoc]
  let c := rt B / rt P
  have hv : 0 ≤ fro (B-(c:ℂ) • P) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [fro_to_rt,conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    he,h.star,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,hp,hp',h.idem,rt_sub,rt_sub,rt_sub,rt_smul,rt_smul,
    rt_smul,hh] at hv
  rw [←ht]
  unfold c at hv
  field_simp at hv ⊢
  linarith

def D (F : Matrix κ ι ℂ) (S : Finset ι) :=
  diagonal (fun i : ↥(univ \ S) => (Real.sqrt (dist F S i):ℂ)⁻¹)

def normalized (F : Matrix κ ι ℂ) (S : Finset ι) :=
  R F S * cols F (univ \ S) * D F S

theorem normalized_image (h : PosDef (gram F S)) :
    R F S * normalized F S = normalized F S := by
  rw [normalized,←Matrix.mul_assoc,←Matrix.mul_assoc,(R_proj h).idem]

theorem normalized_entry (h : PosDef (gram F S)) (i l : ↥(univ \ S)) :
    ((normalized F S)ᴴ * normalized F S) i l =
      (Real.sqrt (dist F S i):ℂ)⁻¹ * residual F S i l * (Real.sqrt (dist F S l):ℂ)⁻¹ := by
  have he : (D F S)ᴴ = D F S := by
    ext x y
    by_cases h : x=y <;> simp [h,D,Ne.symm]
  rw [normalized,conjTranspose_mul,he,conjTranspose_mul,(R_proj h).star,
    Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc (R F S),←Matrix.mul_assoc (R F S),
    (R_proj h).idem]
  simp only [←Matrix.mul_assoc]
  rw [D,Matrix.mul_diagonal,Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mul]
  change _ * (Fᴴ * (R F S * F)) i l * _ = _
  rw [←Matrix.mul_assoc];rfl


end Noise

end ManovaMoments
