module

public import Proofs.ConvexLawBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

def D (a : κ → ℝ) : Mat κ := diagonal (fun i => (a i:ℂ))

theorem D_mul (a b : κ → ℝ) : D a*D b = D (fun i => a i*b i) := by
  simp [D,diagonal_mul_diagonal]

omit [Fintype κ] in
theorem D_star (a : κ → ℝ) : (D a)ᴴ = D a := by
  simp [D]

omit [Fintype κ] in
theorem D_pos (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i) : PosSemidef (D a) :=
  posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast ha i)

def sandwich (V : Matrix κ ι ℂ) (a : κ → ℝ) := Vᴴ * D a * V

omit [DecidableEq ι] in
theorem sandwich_psd (V : Matrix κ ι ℂ) (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    PosSemidef (sandwich V a) := (D_pos _ ha).conjTranspose_mul_mul_same _

omit [DecidableEq ι] in
theorem sandwich_trace (V : Matrix κ ι ℂ) (hv : V*Vᴴ=1) (a : κ → ℝ) :
    rt (sandwich V a) = ∑ i, a i := by
  rw [rt,sandwich,trace_mul_cycle,hv,Matrix.one_mul]
  simp [D,trace_diagonal,Complex.re_sum]

omit [Fintype ι] [DecidableEq ι] in
theorem sandwich_root (V : Matrix κ ι ℂ) (a : κ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    let U := D (fun i => Real.sqrt (a i)) * V
    Uᴴ*U = sandwich V a := by
  dsimp only
  rw [conjTranspose_mul,D_star,←Matrix.mul_assoc,Matrix.mul_assoc Vᴴ _ (D _),D_mul]
  simp only [Real.mul_self_sqrt (ha _),sandwich]

omit [DecidableEq ι] in
theorem decompose (F : Matrix κ ι ℂ) (hf : PosDef (F*Fᴴ)) :
    ∃ (V : Matrix κ ι ℂ), V*Vᴴ = 1 ∧ Vᴴ*V = rowProjection F ∧
      Fᴴ*F = sandwich V (lambdas F) := by
  let U := (hf.isHermitian.eigenvectorUnitary : Mat κ)
  have hu : U*Uᴴ = 1 := hf.isHermitian.eigenvectorUnitary.2.2
  have he : F*Fᴴ = rotateDiag U (lambdas F) := hf.isHermitian.spectral_theorem
  let a := fun i => (Real.sqrt (lambdas F i))⁻¹
  let T := rotateDiag U a
  let V := Uᴴ*(T*F)
  have hl (i : κ) : 0 < lambdas F i := hf.eigenvalues_pos i
  have hd : (fun i => a i*lambdas F i*a i) = (fun _ => 1) := by
    funext i
    unfold a
    rw [mul_comm _ (lambdas F i),mul_assoc,←mul_inv,Real.mul_self_sqrt (hl i).le,
      mul_inv_cancel₀ (hl i).ne']
  have ht : Tᴴ=T := (rotate_star _ _).eq
  have hr : T * (F*Fᴴ) * T = 1 := by
    unfold T
    rw [he,rotate_mul _ hu,rotate_mul _ hu,hd,scalar_rotate _ hu]
  have hi : (F*Fᴴ)⁻¹=T*T := by
    apply Matrix.inv_eq_right_inv
    rw [←Matrix.mul_assoc,show F*Fᴴ*T=T*(F*Fᴴ) by
      unfold T;rw [he,rotate_mul _ hu,rotate_mul _ hu];simp [mul_comm],hr]
  refine ⟨V,?_,?_,?_⟩
  · have hh : T*F*(T*F)ᴴ = 1 := by
      rw [conjTranspose_mul,ht,←Matrix.mul_assoc,Matrix.mul_assoc T F,hr]
    rw [show V = Uᴴ*(T*F) from rfl,conjTranspose_mul,conjTranspose_conjTranspose,
      ←Matrix.mul_assoc,Matrix.mul_assoc _ (T*F),hh,Matrix.mul_one]
    exact mul_eq_one_comm.mp hu
  · unfold V
    rw [conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,Matrix.mul_assoc _ U,
      hu,Matrix.mul_one,conjTranspose_mul,ht,rowProjection,hi]
    simp only [Matrix.mul_assoc]
  have hz : T*U*D (lambdas F)*Uᴴ*T = 1 := by
    rw [Matrix.mul_assoc T U,Matrix.mul_assoc T _ Uᴴ]
    rw [he] at hr
    exact hr
  unfold sandwich V
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,ht]
  calc
    _ = Fᴴ * (T*U*D (lambdas F)*Uᴴ*T) * F := by rw [hz,Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end ConvexLaw

end ManovaMoments
