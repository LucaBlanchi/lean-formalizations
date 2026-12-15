module

public import Matrices.SplitBasis
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section


namespace Matrices
open Module
variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (L : Submodule R M) [Module.Free R (M ⧸ L)]
    (b : Basis ι R L) (c : Basis κ R (M ⧸ L))

@[simp] theorem splitBasis_repr_inr (x : M) (j : κ) :
    (splitBasis L b c).repr x (Sum.inr j) = c.repr (L.mkQ x) j := by
  simp [splitBasis, splitEquiv_snd]

theorem adapted_operator_lower [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : M →ₗ[R] M) (h : ∀ x ∈ L, A x ∈ L) (i : ι) (j : κ) :
    LinearMap.toMatrix (splitBasis L b c) (splitBasis L b c) A (.inr j) (.inl i) = 0 := by
  rw [LinearMap.toMatrix_apply, splitBasis_inl, splitBasis_repr_inr]
  have he : L.mkQ (A (b i)) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (h _ (b i).property)
  rw [he, map_zero]
  rfl

theorem adapted_operator_iff [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : M →ₗ[R] M) :
    (∀ x ∈ L, A x ∈ L) ↔
    ∀ i j, LinearMap.toMatrix (splitBasis L b c) (splitBasis L b c) A (.inr j) (.inl i) = 0 := by
  constructor
  · intro h i j
    exact adapted_operator_lower L b c A h i j
  intro h
  have hf : L.mkQ.comp (A.comp L.subtype) = 0 := by
    apply b.ext
    intro i
    apply c.repr.injective
    ext j
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply,
      map_zero, Finsupp.zero_apply, LinearMap.toMatrix_apply, splitBasis_inl,
      splitBasis_repr_inr] using h i j
  intro x hx
  have he := LinearMap.congr_fun hf (⟨x,hx⟩ : L)
  exact (Submodule.Quotient.mk_eq_zero L).mp he
end Matrices
