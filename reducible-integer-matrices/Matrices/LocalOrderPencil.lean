module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

namespace Matrices.LocalOrder

open Module LinearMap

/-- An invertible member with a commuting operator coefficient yields an
invertible member with scalar coefficient over the algebraic closure. -/
theorem scalar_pencil {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (D M B : End K V)
    (hd : ∀ x,D (B x) = B (D x)) (hm : ∀ x,M (B x) = B (M x))
    (h : Function.Bijective (D + M.comp B)) :
    ∃ t : K,Function.Bijective (D + t • M) := by
  let e := LinearEquiv.ofBijective (D + M.comp B) h
  let C : End K V := e.symm.toLinearMap.comp M
  obtain ⟨t,ht⟩ := ((B.finite_hasEigenvalue.prod C.finite_hasEigenvalue).image
    (fun z : K × K => z.1 - z.2⁻¹)).exists_notMem
  refine ⟨t,?_⟩
  suffices hi : Function.Injective (D + t • M) from ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra hk
  let W := LinearMap.ker (D + t • M)
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hk
  have hw : ∀ ⦃x⦄,x ∈ W → B x ∈ W := by
    intro x hx
    change D x + t • M x = 0 at hx
    change D (B x) + t • M (B x) = 0
    rw [hd,hm,← map_smul,← map_add,hx,map_zero]
  obtain ⟨l,hl⟩ := Module.End.exists_eigenvalue (B.restrict hw)
  obtain ⟨x,hx⟩ := hl.exists_hasEigenvector
  have hbx : B x.val = l • x.val := congrArg Subtype.val hx.apply_eq_smul
  have hn : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have he : e x.val = (l-t) • M x.val := by
    have hu : D x.val + t • M x.val = 0 := x.property
    change D x.val + M (B x.val) = _
    rw [hbx,map_smul,eq_neg_of_add_eq_zero_left hu,sub_smul,sub_eq_neg_add]
  have hlt : l-t ≠ 0 := by
    intro hh
    rw [hh,zero_smul] at he
    exact hn (e.injective (he.trans (map_zero e).symm))
  have hcx : C x.val = (l-t)⁻¹ • x.val := by
    apply e.injective
    change e (e.symm (M x.val)) = _
    rw [e.apply_symm_apply,map_smul,he,inv_smul_smul₀ hlt]
  have hb : B.HasEigenvalue l :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hbx,hn⟩
  have hc : C.HasEigenvalue (l-t)⁻¹ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hcx,hn⟩
  exact ht ⟨(l,(l-t)⁻¹),⟨hb,hc⟩,by simp⟩

end Matrices.LocalOrder
