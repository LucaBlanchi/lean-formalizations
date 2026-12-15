module

public import Matrices.IntegralBlock
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section


/-! Reindexing sums over the additive subgroup of integral matrices. -/
namespace Matrices

noncomputable def integralBlockEquiv (ι κ : Type*) : Matrix ι κ ℤ ≃ integralBlock ι κ where
  toFun X := ⟨X.map (Int.cast : ℤ → ℝ), fun i j => ⟨X i j, rfl⟩⟩
  invFun A := Matrix.of fun i j => (A.property i j).choose
  left_inv X := by
    ext i j
    apply Int.cast_injective (α := ℝ)
    exact (show ∃ z : ℤ, (z : ℝ) = (X i j : ℝ) from ⟨X i j, rfl⟩).choose_spec
  right_inv A := by
    apply Subtype.ext
    ext i j
    exact (A.property i j).choose_spec

variable {ι κ : Type*}

@[simp] theorem integralBlockEquiv_apply (X : Matrix ι κ ℤ) :
    (integralBlockEquiv ι κ X).val = X.map (Int.cast : ℤ → ℝ) := rfl

instance integralBlock_countable [Finite ι] [Finite κ] : Countable (integralBlock ι κ) := by
  let _ : Countable (Matrix ι κ ℤ) := inferInstanceAs (Countable (ι → κ → ℤ))
  exact (integralBlockEquiv ι κ).surjective.countable

theorem tsum_integralBlock {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : Matrix ι κ ℝ → α) :
    (∑' A : integralBlock ι κ, f A.val) = ∑' X : Matrix ι κ ℤ, f (X.map (Int.cast : ℤ → ℝ)) :=
  ((integralBlockEquiv ι κ).tsum_eq (fun A => f A.val)).symm

end Matrices
