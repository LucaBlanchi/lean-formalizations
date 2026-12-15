module

public import Matrices.RationalSectionSpan
public import Matrices.PrimitiveQuotient
public import Mathlib.LinearAlgebra.Span.TensorProduct
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section


namespace Matrices
open Submodule Module TensorProduct

variable {ι : Type*} [Fintype ι] (P : Submodule ℚ (ι → ℚ))

theorem rationalSection_free : Module.Free ℤ (rationalSection P) := by infer_instance
theorem rationalSection_finite : Module.Finite ℤ (rationalSection P) := by infer_instance

theorem rationalSection_split :
    ∃ s : ((ι → ℤ) ⧸ rationalSection P) →ₗ[ℤ] (ι → ℤ),
      (rationalSection P).mkQ.comp s = LinearMap.id :=
  latticeSection_split (castRatVec ι) P

/-- Extending the section by scalars recovers the rational subspace. -/
noncomputable def rationalSection_equiv : ℚ ⊗[ℤ] (rationalSection P) ≃ₗ[ℚ] P := by
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let e := equivMapOfInjective (castRatVec ι) castRatVec_injective (rationalSection P)
  exact (e.baseChange ℤ ℚ _ _).trans (((rationalSection P).map (castRatVec ι)).tensorEquivSpan ℚ
    |>.trans (LinearEquiv.ofEq _ _ (rationalSection_span P)))

theorem rationalSection_rank : finrank ℤ (rationalSection P) = finrank ℚ P := by
  let b := Module.Free.chooseBasis ℤ (rationalSection P)
  rw [finrank_eq_card_basis b, finrank_eq_card_basis ((b.baseChange ℚ).map (rationalSection_equiv P))]

@[simp] theorem rationalSection_equiv_tmul (q : ℚ) (z : rationalSection P) :
    (rationalSection_equiv P (q ⊗ₜ[ℤ] z) : ι → ℚ) = q • castRatVec ι z := rfl

noncomputable def rationalSection_basis {κ : Type*} (b : Basis κ ℤ (rationalSection P)) :
    Basis κ ℚ P := (b.baseChange ℚ).map (rationalSection_equiv P)

@[simp] theorem rationalSection_basis_apply {κ : Type*} (b : Basis κ ℤ (rationalSection P)) (i : κ) :
    (rationalSection_basis P b i : ι → ℚ) = castRatVec ι (b i) := by
  simp [rationalSection_basis]

end Matrices
