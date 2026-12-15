module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section


/-! Generating the original lattice from a kernel generator and lifts (§2). -/
namespace Matrices

open Submodule

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] {n : ℕ}

theorem span_lifts_eq (p : E →ₗ[ℤ] F) {L : Submodule ℤ E} {x : E} (hx : x ∈ L)
    (hker : L ⊓ LinearMap.ker p ≤ ℤ ∙ x) (v : Fin n → E) (hv : ∀ i, v i ∈ L)
    (hspan : span ℤ (Set.range (fun i => p (v i))) = L.map p) :
    span ℤ (Set.range (Fin.cons x v : Fin (n+1) → E)) = L := by
  have hle : span ℤ (Set.range v) ≤ L := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hv i
  have he : (span ℤ (Set.range v)).map p = L.map p := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hspan
  rw [Fin.range_cons, span_insert]
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem ..).mpr hx) hle) ?_
  intro y hy
  have hpy : p y ∈ (span ℤ (Set.range v)).map p := by
    rw [he]
    exact ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hez⟩ := hpy
  have hdiff : y - z ∈ L ⊓ LinearMap.ker p := by
    refine ⟨L.sub_mem hy (hle hz), ?_⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub, hez, sub_self])
  exact Submodule.mem_sup.mpr ⟨y - z, hker hdiff, z, hz, sub_add_cancel _ _⟩

end Matrices
