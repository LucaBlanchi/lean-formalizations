module

public import Matrices.ExactCell
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

namespace Matrices
open Set MeasureTheory
noncomputable section

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]
  {Γ : AddSubgroup E} {s : Set E}

theorem exactCell_cocompact (hs : ExactCell Γ s) (hc : IsCompact (closure s)) :
    CompactSpace (E ⧸ Γ) := by
  let f : E → E ⧸ Γ := QuotientAddGroup.mk
  have he : f '' closure s = univ := by
    refine eq_univ_iff_forall.mpr fun y => ?_
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective Γ y
    obtain ⟨a,ha,_⟩ := hs x
    refine ⟨a.val+x,subset_closure ha,?_⟩
    exact (QuotientAddGroup.eq_iff_sub_mem (N := Γ)).mpr (by rw [add_sub_cancel_right];exact a.property)
  rw [← isCompact_univ_iff,← he]
  exact hc.image QuotientAddGroup.continuous_mk

variable (ι : Type*)

def additiveCopies (Γ : AddSubgroup E) : AddSubgroup (ι → E) where
  carrier := {x | ∀ i, x i ∈ Γ}
  zero_mem' _ := Γ.zero_mem
  add_mem' hx hy i := Γ.add_mem (hx i) (hy i)
  neg_mem' hx i := Γ.neg_mem (hx i)

omit [TopologicalSpace E] in
theorem exactCell_product (hs : ExactCell Γ s) :
    ExactCell (additiveCopies ι Γ) (pi univ fun _ => s) := by
  intro x
  choose a ha hu using fun i => hs (x i)
  refine ⟨⟨fun i => (a i).val,fun i => (a i).property⟩,fun i _ => ha i,?_⟩
  intro b hb
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (hu i ⟨b.val i,b.property i⟩ (hb i (mem_univ i)))

theorem exactCell_product_cocompact (hs : ExactCell Γ s) (hc : IsCompact (closure s)) :
    CompactSpace ((ι → E) ⧸ additiveCopies ι Γ) := by
  apply exactCell_cocompact (exactCell_product ι hs)
  rw [closure_pi_set]
  exact isCompact_univ_pi fun _ => hc

theorem additiveCopies_discrete [Finite ι] [DiscreteTopology Γ] [IsTopologicalAddGroup E] :
    DiscreteTopology (additiveCopies ι Γ) := by
  let f (x : additiveCopies ι Γ) (i : ι) : Γ := ⟨x.val i,x.property i⟩
  have hf : Continuous f := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : ({0} : Set (additiveCopies ι Γ)) = f ⁻¹' {0} := by
    ext x
    constructor
    · rintro rfl; rfl
    · intro h
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun (show f x = 0 from h) i))
  rw [he]
  exact (isOpen_discrete _).preimage hf

omit [AddCommGroup E] in
theorem exactCell_product_measurable [Finite ι] [MeasurableSpace E]
    [MeasurableSpace (ι → E)] [OpensMeasurableSpace (ι → E)] [BorelSpace E]
    (hs : MeasurableSet s) : MeasurableSet (pi (univ : Set ι) fun _ => s) := by
  rw [show (pi (univ : Set ι) fun _ => s) = ⋂ i : ι, (fun x : ι → E => x i) ⁻¹' s by
    ext x;simp]
  exact MeasurableSet.iInter fun i => (continuous_apply i).measurable hs

end
end Matrices
