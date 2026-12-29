module

public import Proofs.Homotopy

@[expose] public section

namespace JSJLocal

open Set Metric Topology ContinuousMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {ξ x b : E} {ε t : ℝ}

theorem cusp_contractible (hK : Convex ℝ K) (hn : K.Nonempty)
    (h : K ⊆ closedBall (0:E) 1) : ContractibleSpace (Cusp K) := by
  obtain ⟨x,hx⟩ := hn
  by_cases hh : ∃ y ∈ K, y ≠ x
  · obtain ⟨y,hy,hyx⟩ := hh
    have hm := strictConvex_closedBall ℝ (0:E) 1 (h hy) (h hx) hyx
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    rw [interior_closedBall _ one_ne_zero] at hm
    exact contractible_point hK
      (hK hy hx (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) h hm
  · have he : ContinuousMap.id (Cusp K) = ContinuousMap.const (Cusp K) ⟨x,hx⟩ := by
      ext ⟨y,hy⟩
      have hyx : y = x := by_contra fun hne => hh ⟨y,hy,hne⟩
      subst y
      rfl
    exact (contractible_iff_id_nullhomotopic _).mpr ⟨⟨x,hx⟩,he ▸ Homotopic.refl _⟩

theorem ideal_hull (h : K ⊆ closedBall (0:E) 1) :
    convexHull ℝ K ⊆ ball (0:E) 1 ∪ K := by
  apply convexHull_min subset_union_right
  have hh : ball (0:E) 1 ∪ K ⊆ closedBall (0:E) 1 :=
    union_subset ball_subset_closedBall h
  apply convex_iff_openSegment_subset.mpr
  rintro x hx y hy z ⟨a,b,ha,hb,hab,rfl⟩
  by_cases he : x = y
  · subst y
    rwa [← add_smul, hab, one_smul]
  · have hm := strictConvex_closedBall ℝ (0:E) 1 (hh hx) (hh hy) he ha hb hab
    rw [interior_closedBall _ one_ne_zero] at hm
    exact .inl hm

theorem convex_contractible (h : K ⊆ closedBall (0:E) 1) (hn : K.Nonempty) :
    ContractibleSpace (Cusp (convexHull ℝ K)) :=
  cusp_contractible (convex_convexHull ℝ K) (hn.mono (subset_convexHull ℝ K))
    (convexHull_min h (convex_closedBall _ _))

theorem klein_contractible (h : K ⊆ closedBall (0:E) 1) :
    ContractibleSpace (Cusp (ball (0:E) 1 ∪ K)) := by
  have hh := ideal_hull (union_subset (ball_subset_closedBall (x := (0:E)) (ε := 1)) h)
  rw [← union_assoc, union_self] at hh
  exact cusp_contractible (convexHull_eq_self.mp (subset_antisymm hh (subset_convexHull ℝ _)))
    ⟨0,.inl (mem_ball_self one_pos)⟩ (union_subset ball_subset_closedBall h)

end JSJLocal
