module

public import Proofs.Stitch

@[expose] public section
namespace EhrhartCaps
open Set
variable {ι J : Type} [Fintype ι] {D : ℕ} (C : J → Cut ι) (P : Set (ι → ℝ))

def hull (s : Finset J) := convexHull ℝ (body C P s)

omit [Fintype ι] in
theorem core_poly (hp : Polytope P 1) (hr : ∀ i, Cut.Regular D (C i)) (s : Finset J) :
    Polytope (convexHull ℝ (P ∪ ⋃ i ∈ s, (C i).base)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [hp.convex.convexHull_eq] using hp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, union_comm (C i).base,← union_assoc,
      ← convexHull_convexHull_union_left]
    exact ih.hull_union (hr i).base

theorem assembly [Fintype J] (hp : Polytope P 1)
    (hr : ∀ i, Cut.Regular D (C i))
    (hf : ∀ i, P ⊆ (C i).beyond) (hd : ∀ i j, i ≠ j → (C j).cap ⊆ (C i).beyond) :
    Polytope (hull C P Finset.univ) D ∧
    IsPolynomial (L (hull C P Finset.univ) - ∑ i, L (C i).cap) := by
  let s : Finset J := Finset.univ
  let A := convexHull ℝ (P ∪ ⋃ i ∈ s, (C i).base)
  have hA := core_poly C P hp hr s
  have hb (i : J) : (C i).base ⊆ A := by
    intro x hx
    apply subset_convexHull
    exact .inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hx⟩)
  have hg (i : J) : A ⊆ (C i).far := by
    refine convexHull_min (union_subset ((hf i).trans (C i).beyond_far)
      (iUnion₂_subset fun j _ => ?_)) (C i).far_convex
    by_cases h : i=j
    · subst j; exact (C i).base_far
    exact (C j).base_subset.trans ((hd i j h).trans (C i).beyond_far)
  have h := stitch C A hA hr hb hg hd s
  have e : hull C P Finset.univ = body C A s := by
    refine Subset.antisymm (convexHull_min ?_ h.1.convex) ?_
    · have hp' : P ⊆ A := subset_union_left.trans (subset_convexHull ℝ _)
      exact union_subset_union hp' Subset.rfl
    · exact union_subset (convexHull_mono (union_subset_union Subset.rfl
        (iUnion₂_mono fun i _ => (C i).base_subset)))
        (subset_union_right.trans (subset_convexHull _ _))
  rw [e]
  exact h
end EhrhartCaps
