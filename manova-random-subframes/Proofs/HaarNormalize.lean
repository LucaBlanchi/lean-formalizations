module

public import Proofs.HaarCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Haar
open MeasureTheory Filter Topology Module
open scoped InnerProductSpace RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : Submodule ℝ E} {x y z u v : E} {a b c d t r s L γ p η : ℝ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Normalized (F Z : Matrix κ ι ℂ) : Prop where
  ortho : Z*Zᴴ=1
  pos : PosDef (F*Fᴴ)
  unit : ∀ i, (Fᴴ*F) i i = 1
  real : ∀ i j, (F i j).im=0
  factor : ∀ i j, Z i j = F i j * Real.sqrt (squared (fun k => Z k j))
  close : ∀ γ ρ : ℝ, 0 < γ → 0 < ρ →
      sqm (((Real.sqrt ρ:ℝ):ℂ) • F - ((Real.sqrt (ρ/γ):ℝ):ℂ) • Z) ≤ ρ/γ^2*diagCost (Zᴴ*Z) γ

theorem normalization [Nonempty κ] (Z : Matrix κ ι ℂ) (h : Z*Zᴴ=1) (hrz : ∀ i j, (Z i j).im=0) :
    ∃ F : Matrix κ ι ℂ, Normalized F Z := by
  let z (i : ι) := fun j => Z j i
  choose f hf hreal hcols using fun i => unit_factor (z i) (fun j => hrz j i)
  let F : Matrix κ ι ℂ := of fun j i => f i j
  let D := diagonal (fun i => (Real.sqrt (squared (z i)):ℂ))
  have hd : F*D=Z := by
    ext j i
    rw [mul_diagonal]
    exact (hcols i j).symm
  have hh : Injective Fᴴ.mulVec := by
    intro x y he
    have hu := congrArg (fun u => Z *ᵥ Dᴴ *ᵥ u) he
    simp only [mulVec_mulVec,←conjTranspose_mul,hd,h,one_mulVec] at hu
    exact hu
  refine ⟨F,h,?_,?_,fun i j => hreal j i,fun i j => hcols j i,?_⟩
  · have hu := PosDef.one.conjTranspose_mul_mul_same hh
    rwa [conjTranspose_conjTranspose,Matrix.mul_one] at hu
  · intro i
    rw [diag_gram,←Complex.ofReal_one];exact congrArg Complex.ofReal (hf i)
  intro γ ρ hg hr
  rw [sqm_cols,diagCost,Finset.mul_sum]
  apply sum_le_sum;intro i _
  rw [diag_gram,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact one_column hg hr (z i) (f i) (hf i) (hcols i)



end Haar

end ManovaMoments
