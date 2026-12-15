module

public import Matrices.QuarticD4Count
public import Matrices.QuarticCriterion
public import Matrices.RegionIntegerMatrix

@[expose] public section

namespace Matrices
open Polynomial Finset Filter Asymptotics
open scoped Classical
noncomputable section

/-- Exceptional irreducibles whose characteristic polynomial does not become even. -/
def quarticAsymmetric (b : Body) (T : ℝ) :=
  (intEntryBound_finite 4 T).toFinset.filter fun A =>
    A.map (Int.castRingHom ℚ) ∈ exceptionalIrreducibles 4 b T ∧ ¬CenteredEven A

theorem quarticAsymmetric_criterion {b : Body} {T : ℝ} {A : IntSquare 4}
    (h : A ∈ quarticAsymmetric b T) :
    IntEntryBound T A ∧ ¬CenteredEven A ∧ (Quartic.Paired (quarticB A) (quarticC A) (quarticD A) ∨
      Quartic.SquareResolvent (quarticB A) (quarticC A) (quarticD A)) := by
  obtain ⟨hb,ha,he⟩ := mem_filter.mp h
  obtain ⟨_,hi,hg⟩ := mem_family.mp ha
  exact ⟨(Set.Finite.mem_toFinset _).mp hb,he,Quartic.exceptional_criterion hi hg⟩

theorem quartic_exceptional_cover (b : Body) (T : ℝ) :
    exceptionalCount 4 b T ≤ reducibleCount 4 b T +
      ((quarticDihedral b T).card + ((quarticNonDihedral b T).card + (quarticAsymmetric b T).card)) := by
  rw [exceptional_decomposition (by decide : 0 < 4)]
  apply Nat.add_le_add_left
  let f (A : IntSquare 4) := A.map (Int.castRingHom ℚ)
  have hf : Function.Injective f := by
    intro A B hab
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hab)
  have he : exceptionalIrreducibles 4 b T ⊆
      (quarticIrred b T ∪ quarticAsymmetric b T).image f := by
    intro A h
    obtain ⟨hr,hi,_⟩ := mem_family.mp h
    let x : {A : Mat 4 // InRegion b T A} := ⟨A,hr⟩
    let B := regionIntegerMatrix x
    have hb : IntEntryBound T B := regionIntegerMatrix_bound x
    have hm : f B = A := regionIntegerMatrix_map x
    refine mem_image.mpr ⟨B,mem_union.mpr ?_,hm⟩
    by_cases hv : CenteredEven B
    · exact Or.inl (mem_filter.mpr ⟨mem_centeredEvenFamily.mpr ⟨hb,by change InRegion b T (f B);rwa [hm],hv⟩,
        show Irreducible (f B).charpoly by rw [hm];exact hi⟩)
    · exact Or.inr (mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hb,by change f B ∈ exceptionalIrreducibles 4 b T;rwa [hm],hv⟩)
  have hd : Disjoint (quarticIrred b T) (quarticAsymmetric b T) := by
    apply disjoint_left.mpr
    intro A ha hb
    exact (mem_filter.mp hb).2.2 (mem_centeredEvenFamily.mp (mem_filter.mp ha).1).2.2
  refine (card_le_card he).trans ?_
  rw [card_image_of_injective _ hf,card_union_of_disjoint hd,← add_assoc,
    quarticDihedral,quarticNonDihedral,card_filter_add_card_filter_not]

end
end Matrices
