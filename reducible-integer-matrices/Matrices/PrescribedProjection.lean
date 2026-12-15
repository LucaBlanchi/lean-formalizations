module

public import Matrices.PrescribedSplit
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

namespace Matrices.Prescribed

open Matrix Polynomial Module

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {B : Matrix ι ι K} {C : Matrix κ κ K}
    {Z : Matrix ι κ K} {f : K[X]}
    (hf : f.Separable) (hB : aeval B f = 0) (hC : aeval C f = 0)

noncomputable def interProjection : Module.End K (Matrix ι κ K) :=
  (LinearMap.ker (sylvester B C)).projection _ (sylvester_complement hf hB hC).symm

theorem interProjection_commutes (Z : Matrix ι κ K) :
    interProjection hf hB hC Z * C = B * interProjection hf hB hC Z :=
  sub_eq_zero.mp (((LinearMap.ker (sylvester B C)).projectionOnto _
    (sylvester_complement hf hB hC).symm Z).property)

/-- The upper-right block is p'(B) times the projected entry. -/
theorem aeval_primary_pair (Z : Matrix ι κ K) :
    aeval (fromBlocks B Z 0 C) f =
      fromBlocks 0 (aeval B (derivative f) * interProjection hf hB hC Z) 0 0 := by
  let V := interProjection hf hB hC Z
  obtain ⟨X,hX⟩ := Submodule.sub_projection_mem (sylvester_complement hf hB hC).symm Z
  change X*C-B*X = Z-V at hX
  let U := fromBlocks (1 : Matrix ι ι K) X 0 (1 : Matrix κ κ K)
  have he : U * fromBlocks B V 0 C = fromBlocks B Z 0 C * U := by
    simp [U, fromBlocks_multiply]
    rw [show X*C = Z-V+B*X by rw [← hX];abel]
    abel
  have hi : U * fromBlocks 1 (-X) 0 1 = 1 := by simp [U, fromBlocks_multiply]
  have hp := intertwine_aeval he f
  rw [aeval_intertwiner (interProjection_commutes hf hB hC Z),hB,hC] at hp
  rw [← Matrix.mul_one (aeval _ _), ← hi, ← Matrix.mul_assoc, ← hp]
  simp [U, fromBlocks_multiply]

theorem projected_injective
    (hin : Function.Injective (aeval (fromBlocks B Z 0 C) f).toBlocks₁₂.mulVec) :
    Function.Injective (interProjection hf hB hC Z).mulVec := by
  rw [aeval_primary_pair hf hB hC, Matrix.toBlocks_fromBlocks₁₂] at hin
  intro x y he
  apply hin
  rw [← mulVec_mulVec,← mulVec_mulVec,he]

/-- D lifts the bases of layers j and j+1 to the ambient space.
Its intertwining identity need only hold modulo ker p(A)^j. -/
theorem adjacent_injective {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ ρ K) (j : ℕ) (D : Matrix ρ (ι ⊕ κ) K)
    (hd : aeval A f ^ j * (D * fromBlocks B Z 0 C - A * D) = 0)
    (hc : Function.Injective fun y : κ → K =>
      (aeval A f ^ (j+1) * D) *ᵥ (Sum.elim 0 y)) :
    Function.Injective (interProjection hf hB hC Z).mulVec := by
  let G := aeval A f ^ j * D
  have he : G * fromBlocks B Z 0 C = A * G := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc] at hd
    have hh : Commute A (aeval A f) := intertwine_aeval (X := A) (B := A) (C := A) rfl f
    unfold G
    rw [← Matrix.mul_assoc A, (hh.pow_right j).eq] 
    exact sub_eq_zero.mp hd
  have hp := intertwine_aeval he f
  rw [aeval_primary_pair hf hB hC] at hp
  have ht : aeval A f * G = aeval A f ^ (j+1) * D := by
    rw [pow_succ', Matrix.mul_assoc]
  rw [ht] at hp
  intro x y heq
  apply hc
  change (aeval A f ^ (j+1) * D) *ᵥ _ = (aeval A f ^ (j+1) * D) *ᵥ _
  rw [← hp]
  simp only [← mulVec_mulVec, fromBlocks_mulVec, zero_mulVec, zero_add,
    show ∀ y : κ → K, (Sum.elim (0 : ι → K) y) ∘ Sum.inr = y from fun _ => rfl,heq]

end Matrices.Prescribed
