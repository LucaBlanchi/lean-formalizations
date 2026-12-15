module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section


namespace Matrices
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Submodule ℤ E) (P : Submodule ℝ E)

/-- An onto map taking lattice points into the section witnesses full span. -/
theorem section_full (hΓ : span ℝ (Γ : Set E) = ⊤)
    (F : E →ₗ[ℝ] P) (hs : Function.Surjective F)
    (hF : ∀ x ∈ Γ, (F x : E) ∈ Γ) :
    span ℝ ((Γ.comap (P.subtype.restrictScalars ℤ)) : Set P) = ⊤ := by
  have he : span ℝ (F '' (Γ : Set E)) = ⊤ := by
    rw [← map_span, hΓ, Submodule.map_top, LinearMap.range_eq_top.mpr hs]
  apply top_unique
  rw [← he]
  apply span_mono
  rintro _ ⟨x, hx, rfl⟩
  exact hF x hx

/-- A section inherits discreteness from the ambient lattice. -/
theorem section_discrete [DiscreteTopology Γ] :
    DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := by
  let L := Γ.comap (P.subtype.restrictScalars ℤ)
  let f : L → Γ := fun x => ⟨(x.val : E), x.property⟩
  have hc : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have he : f ⁻¹' ({0} : Set Γ) = ({0} : Set L) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (Subtype.ext (congrArg (fun y : Γ => (y : E)) h)), by rintro rfl; rfl⟩
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  rw [← he]
  exact (isOpen_discrete _).preimage hc

end Matrices
