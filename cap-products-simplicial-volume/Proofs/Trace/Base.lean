module

public import Proofs.Dimension
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite matrices of right multipliers on free left modules over concrete operator algebras. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]

abbrev Mat (D : Type u) (n m : ℕ) := Fin n → Fin m → D
abbrev Alg (A : VonNeumannAlgebra H) := ↥A.toStarSubalgebra

def row (a : Mat D n m) : (Fin n → D) →ₗ[D] (Fin m → D) where
  toFun x j := ∑ i, x i * a i j
  map_add' x y := by ext j;simp [add_mul,sum_add_distrib]
  map_smul' r x := by ext j;simp [mul_assoc,mul_sum]

def lift {E : Type u} [Ring E] (f : D →+* E) (a : Mat D n m) : Mat E n m :=
  fun i j => f (a i j)

def Normalized (L : Dimension (Alg A)) (ξ : H) :=
  ‖ξ‖ = 1 ∧ ∀ n : ℕ, ∀ P : Mat (Alg A) n n, (∀ i j, ∑ k, P i k * P k j = P i j) →
    L.size (row P).range = ENNReal.ofReal (∑ i, (⟪ξ,(P i i).val ξ⟫_ℂ).re)

def Preserves (f : Alg A →⋆ₐ[ℂ] Alg B) (ξ : H) (η : K) :=
  DenseRange (fun a : Alg A => a.val ξ) ∧ (∀ b : Alg B, b.val η = 0 → b = 0) ∧
  ∀ a : Alg A, ⟪η,(f a).val η⟫_ℂ = ⟪ξ,a.val ξ⟫_ℂ

end CapVolume.Trace
