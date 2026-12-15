module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FreeModule.Basic

@[expose] public section


/-! Passing a primitive flag to the quotient by its first member. -/
namespace Matrices
open Module Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {L N : Submodule R M} (h : L ≤ N)
include h

theorem nested_comap : (N.map L.mkQ).comap L.mkQ = N :=
  comap_map_eq_self (by rw [ker_mkQ]; exact h)

theorem nested_mem (x : M) : L.mkQ x ∈ N.map L.mkQ ↔ x ∈ N := by
  rw [← Submodule.mem_comap, nested_comap h]

noncomputable def nestedEquiv : ((M ⧸ L) ⧸ N.map L.mkQ) ≃ₗ[R] M ⧸ N :=
  quotientQuotientEquivQuotient L N h

@[simp] theorem nestedEquiv_apply (x : M) :
    nestedEquiv h ((N.map L.mkQ).mkQ (L.mkQ x)) = N.mkQ x := rfl

theorem nested_quotient_free [Free R (M ⧸ N)] :
    Free R ((M ⧸ L) ⧸ N.map L.mkQ) :=
  Free.of_equiv (nestedEquiv h).symm

theorem nested_quotient_torsionFree [IsTorsionFree R (M ⧸ N)] :
    IsTorsionFree R ((M ⧸ L) ⧸ N.map L.mkQ) :=
  Function.Injective.moduleIsTorsionFree (nestedEquiv h) (nestedEquiv h).injective
    (fun c x => map_smul _ c x)

theorem nested_saturated [IsDomain R] [IsTorsionFree R (M ⧸ N)]
    {c : R} (hc : c ≠ 0) {x : M ⧸ L} : c • x ∈ N.map L.mkQ ↔ x ∈ N.map L.mkQ := by
  have := nested_quotient_torsionFree h
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero]
  change (N.map L.mkQ).mkQ (c • x) = 0 ↔ (N.map L.mkQ).mkQ x = 0
  rw [map_smul, smul_eq_zero_iff_right hc]

end Matrices
