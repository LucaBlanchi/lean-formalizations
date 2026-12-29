module

public import Proofs.Placement

@[expose] public section
namespace EhrhartCaps
open Filter Set Topology
variable {ι J : Type} [Fintype ι] {D : ℕ}

theorem aux_interior {P : Set (ι → ℝ)} (h : aux ι ⊆ P) : 0 ∈ interior P := by
  rw [mem_interior_iff_mem_nhds]
  apply mem_of_superset _ h
  change ∀ᶠ x : ι → ℝ in 𝓝 0, ∀ i, -1 ≤ x i ∧ x i ≤ 1
  apply eventually_all.mpr
  intro i
  have he : ContinuousAt (fun x : ι → ℝ => x i) 0 := (continuous_apply i).continuousAt
  filter_upwards [he.eventually (p:=fun y => -1<y ∧ y<1) ((lt_mem_nhds (by norm_num)).and (gt_mem_nhds (by norm_num)))] with x hx
  exact ⟨hx.1.le,hx.2.le⟩

def pair (C : J → Cut ι) := Sum.elim C (fun i => (C i).flip)

omit [Fintype ι] in
theorem pair_neg [Fintype J] (C : J → Cut ι) {x : ι → ℝ} (h : x ∈ body (pair C) (aux ι) Finset.univ)
    : -x ∈ body (pair C) (aux ι) Finset.univ := by
  rcases h with h|h
  · exact .inl (aux_neg h)
  obtain ⟨s,_,hs⟩ := Set.mem_iUnion₂.mp h
  apply Or.inr
  rw [Set.mem_iUnion₂]
  cases s with
  | inl i => exact ⟨.inr i,Finset.mem_univ _,((C i).flip_cap _).mpr (by rw [neg_neg];exact hs)⟩
  | inr i => exact ⟨.inl i,Finset.mem_univ _,((C i).flip_cap _).mp hs⟩

omit [Fintype ι] in
theorem pair_symm [Fintype J] (C : J → Cut ι) :
    ∀ x ∈ hull (pair C) (aux ι) Finset.univ, -x ∈ hull (pair C) (aux ι) Finset.univ := by
  let S := body (pair C) (aux ι) Finset.univ
  suffices convexHull ℝ S ⊆ {x | -x ∈ convexHull ℝ S} from fun _ hx => this hx
  refine convexHull_min (fun x hx => subset_convexHull ℝ S (pair_neg C hx)) ?_
  intro x hx y hy u v hu hv he
  rw [mem_ofPred_eq,neg_add,←smul_neg,←smul_neg]
  exact convex_convexHull ℝ _ hx hy hu hv he

omit [Fintype ι] in
theorem pair_separation (C : J → Cut ι)
    (hd : ∀ i j, i ≠ j → (C j).cap ⊆ (C i).beyond)
    (hr : ∀ i j, (C j).flip.cap ⊆ (C i).beyond) :
    ∀ i j, i ≠ j → (pair C j).cap ⊆ (pair C i).beyond := by
  rintro (i|i) (j|j) e x hx
  · exact hd i j (fun h => e (congrArg Sum.inl h)) hx
  · exact hr i j hx
  · exact ((C i).flip_far _).mpr (hr i j (((C j).flip_cap _).mpr (by rw [neg_neg];exact hx)))
  · exact ((C i).flip_far _).mpr (hd i j (fun h => e (congrArg Sum.inr h)) (((C j).flip_cap _).mp hx))

theorem twin [Fintype J] (C : J → Cut ι)
    (hr : ∀ i, Cut.Regular D (C i))
    (hf : ∀ i, aux ι ⊆ (C i).beyond) (hd : ∀ i j, i ≠ j → (C j).cap ⊆ (C i).beyond)
    (he : ∀ i j, (C j).flip.cap ⊆ (C i).beyond) :
    Polytope (hull (pair C) (aux ι) Finset.univ) D ∧
    IsPolynomial (L (hull (pair C) (aux ι) Finset.univ) -
      ((∑ i, L (C i).cap) + ∑ i, L (C i).cap)) := by
  have hr' : ∀ i, Cut.Regular D (pair C i) := by
    rintro (i|i)
    · exact hr i
    · exact (hr i).place unimod_neg Grid.zero
  have hf' : ∀ i, aux ι ⊆ (pair C i).beyond := by
    rintro (i|i) x hx
    · exact hf i hx
    · exact ((C i).flip_far _).mpr (hf i (aux_neg hx))
  have hs := assembly (pair C) _ aux_poly hr' hf' (pair_separation C hd he)
  have e (i : J) : L (pair C (.inr i)).cap = L (C i).cap :=
    Cut.count_place (C i) _ _ unimod_neg Grid.zero
  simpa only [Fintype.sum_sum_type,e] using! hs

end EhrhartCaps
