module

public import Proofs.Top.Intersections

/-! Apply Mayer–Vietoris to the union of the affine charts of complex projective space. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine

def pieces (J L : Finset (Idx n)) := ⋃ i ∈ L, common (insert i J)

lemma pieces_open (J L : Finset (Idx n)) : IsOpen (pieces J L) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => common_open _

lemma pieces_insert (J L : Finset (Idx n)) (a : Idx n) :
    pieces J (insert a L) = common (insert a J) ∪ pieces J L := by
  simp [pieces]

lemma pieces_inter (J L : Finset (Idx n)) (a : Idx n) :
    common (insert a J) ∩ pieces J L = pieces (insert a J) L := by
  ext x
  simp only [Set.mem_inter_iff,pieces,Set.mem_iUnion,common,Set.mem_ofPred_eq,
    Finset.forall_mem_insert]
  constructor
  · rintro ⟨⟨t,p⟩,j,l,h,_⟩
    exact ⟨j,l,h,t,p⟩
  rintro ⟨j,l,h,t,p⟩
  exact ⟨⟨t,p⟩,j,l,h,p⟩

theorem pieces_top (J L : Finset (Idx n)) (p : Disjoint J L) (u : L.Nonempty) :
    TopBound (pieces J L) (J.card+2*(L.card-1)) := by
  induction L using Finset.induction_on generalizing J with
  | empty => simp at u
  | @insert a L q ih =>
    have t : a ∉ J := fun m => disjoint_left.mp p m (mem_insert_self _ _)
    have f : Disjoint J L := Disjoint.mono_right (subset_insert _ _) p
    have r : Disjoint (insert a J) L := by simp [q,f]
    have s := common_top a J t
    rcases L.eq_empty_or_nonempty with l|l
    · subst L
      simpa [pieces] using s
    have g := ih J f l
    have h := ih (insert a J) r l
    rw [card_insert_of_notMem t,←pieces_inter] at h
    have := card_pos.mpr l
    rw [pieces_insert,card_insert_of_notMem q,
      show J.card+2*(L.card+1-1) = J.card+1+2*(L.card-1)+1 by omega]
    exact cover_top_of_top (open_cover (common_open _) (pieces_open _ _)) s g
      (by omega) (by omega) h

theorem space_bound (n : ℕ) : TopBound (Set.univ : Set (Space n)) (2*n) := by
  have e : pieces ∅ (univ : Finset (Idx n)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨a,h⟩ := chart_cover x
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨mem_univ _,by simpa [common]⟩⟩
  have h := pieces_top ∅ (univ : Finset (Idx n)) (by simp) univ_nonempty
  simpa [e,Idx] using h

end Affine

end CapVolume.Top
