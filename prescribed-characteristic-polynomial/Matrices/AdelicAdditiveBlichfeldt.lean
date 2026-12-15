module

public import Matrices.ExactCell
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers

@[expose] public section

namespace Matrices
open MeasureTheory
noncomputable section

variable {E : Type*} [AddCommGroup E] {Γ : AddSubgroup E} {F S : Set E}

theorem exactCell_addEquiv (hF : ExactCell Γ F) (e : E ≃+ E) :
    ExactCell (Γ.map e.toAddMonoidHom) (e '' F) := by
  intro x
  obtain ⟨a,ha,hu⟩ := hF (e.symm x)
  refine ⟨⟨e a,a,a.property,rfl⟩,⟨_,ha,?_⟩,?_⟩
  · rw [map_add,AddEquiv.apply_symm_apply]
  · rintro ⟨_,b,hb,rfl⟩ ⟨y,hy,he⟩
    have hh : b+e.symm x = y := by
      apply e.injective
      rw [map_add,AddEquiv.apply_symm_apply,he]
      rfl
    have h := hu ⟨b,hb⟩ (show b+e.symm x ∈ F by rw [hh];exact hy)
    exact Subtype.ext (congrArg e (congrArg Subtype.val h))

variable [TopologicalSpace E] [IsTopologicalAddGroup E]
  [MeasurableSpace E] [BorelSpace E]

theorem additive_blichfeldt [Countable Γ] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hF : ExactCell Γ F) (e : E ≃+ E) (hm : MeasurableSet (e '' F)) (hs : MeasurableSet S)
    (h : μ (e '' F) < μ S) :
    ∃ a : Γ, a ≠ 0 ∧ ∃ x ∈ S, ∃ y ∈ S, e a.val = x-y := by
  let L := Γ.map e.toAddMonoidHom
  have hc : Countable L := by
    let f (z : Γ) : L := ⟨e z,z,z.property,rfl⟩
    have he : Function.Surjective f := by
      rintro ⟨_,b,hb,rfl⟩
      exact ⟨⟨b,hb⟩,rfl⟩
    exact he.countable
  obtain ⟨u,v,hne,hd⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (exactCell_fundamental (exactCell_addEquiv hF e) hm μ) hs.nullMeasurableSet h
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,he⟩ := Set.not_disjoint_iff.mp hd
  obtain ⟨a,ha,he'⟩ := (u-v).property
  change e a = u.val-v.val at he'
  change v.val+y=u.val+x at he
  refine ⟨⟨a,ha⟩,?_,y,hy,x,hx,he'.trans ?_⟩
  · intro hh
    have hh' : a = 0 := congrArg Subtype.val hh
    rw [hh',map_zero] at he'
    exact hne (Subtype.ext (sub_eq_zero.mp he'.symm))
  · exact sub_eq_sub_iff_add_eq_add.mpr (he.symm.trans (add_comm _ _))

end
end Matrices
