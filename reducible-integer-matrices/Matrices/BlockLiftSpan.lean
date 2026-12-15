module

public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section


namespace Matrices
open Submodule

/-- A basis of the section and any lifts of generators of the projected
lattice generate the original lattice. -/
theorem block_lift_span {E F ι κ : Type*} [AddCommGroup E] [AddCommGroup F]
    (p : E →ₗ[ℤ] F) {L : Submodule ℤ E} (v : ι → E) (w : κ → E)
    (hv : span ℤ (Set.range v) = L ⊓ LinearMap.ker p)
    (hw : ∀ i, w i ∈ L)
    (hp : span ℤ (Set.range (fun i => p (w i))) = L.map p) :
    span ℤ (Set.range v) ⊔ span ℤ (Set.range w) = L := by
  have hle : span ℤ (Set.range w) ≤ L := span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hw i)
  have he : (span ℤ (Set.range w)).map p = L.map p := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hp
  refine le_antisymm (sup_le (by rw [hv]; exact inf_le_left) hle) ?_
  intro x hx
  have hpx : p x ∈ (span ℤ (Set.range w)).map p := by rw [he]; exact ⟨x,hx,rfl⟩
  obtain ⟨z,hz,hez⟩ := hpx
  have hdiff : x-z ∈ span ℤ (Set.range v) := by
    rw [hv]
    exact ⟨L.sub_mem hx (hle hz), LinearMap.mem_ker.mpr (by rw [map_sub, hez, sub_self])⟩
  exact Submodule.mem_sup.mpr ⟨x-z,hdiff,z,hz,sub_add_cancel _ _⟩
end Matrices
