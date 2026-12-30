module
public import Proofs.Necessity.Perturb

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} [Fintype ι] {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}

variable {V : Finset (ι → ℝ)}
theorem large_peak (hx : x ∈ V) (hy : y ∈ V) (lt : f y < f x) (hm : ∀ z ∈ V, f z ≤ f x) :
    ∃ k : (ι → ℝ) →ₗ[ℝ] ℝ, k y < k x ∧ (∀ z ∈ V, k z ≤ k x) ∧
      dim (V:Set (ι → ℝ)) ≤ dim (peak V x k : Set (ι → ℝ)) + 1 := by
  let T : Finset (Finset (ι → ℝ)) := V.powerset.filter fun S =>
    ∃ k : (ι → ℝ) →ₗ[ℝ] ℝ, k y < k x ∧ (∀ z ∈ V, k z ≤ k x) ∧ peak V x k = S
  have mem (k : (ι → ℝ) →ₗ[ℝ] ℝ) (a : k y < k x) (b : ∀ z ∈ V, k z ≤ k x) : peak V x k ∈ T :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),k,a,b,rfl⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image T card ⟨_,mem f lt hm⟩
  obtain ⟨k,a,b,rfl⟩ := (mem_filter.mp hs).2
  refine ⟨k,a,b,le_of_not_gt fun h => ?_⟩
  obtain ⟨g,u,v,t⟩ := perturb hx hy a b h
  exact (card_lt_card t).not_ge (hmax _ (mem g u v))

theorem facet (hp : Polytope P D) (hne : P.Nonempty) (pos : 0 < dim P) :
    ∃ F, Face P F ∧ dim F + 1 = dim P := by
  obtain ⟨V,rfl,_⟩ := hp
  have hn : V.Nonempty := by
    by_contra e
    simp [not_nonempty_iff_eq_empty.mp e] at hne
  unfold dim at pos
  rw [affineSpan_convexHull] at pos
  obtain ⟨a,ha⟩ := hn
  obtain ⟨g,_,b,hb,hg⟩ := separate (S:={a}) (P:=↑V) rfl ha (by
    unfold dim
    rw [direction_affineSpan ℝ {a},vectorSpan_singleton]
    simpa using pos)
  obtain ⟨u,hu,hm⟩ := exists_max_image V g ⟨a,ha⟩
  obtain ⟨k,lt,bound,hi⟩ := large_peak hu ha (hg.trans_le (hm b hb)) hm
  let H := convexHull ℝ (V:Set (ι → ℝ))
  have hk : ∀ z ∈ H, k z ≤ k u := fun _ hz =>
    convexHull_min (t:={z | k z ≤ k u}) (fun z hz => bound z hz)
      (convex_halfSpace_le k.isLinear _) hz
  have incl := subset_convexHull ℝ (V:Set (ι → ℝ))
  refine ⟨_,linear_face (convex_convexHull _ _) (incl hu) hk,le_antisymm
    (dim_strict (incl hu) (incl ha) lt) ?_⟩
  have md : dim H = dim (V:Set (ι → ℝ)) := by unfold dim H;rw [affineSpan_convexHull]
  change dim H ≤ _
  rw [md]
  refine hi.trans (Nat.add_le_add_right (mono ?_) 1)
  intro z hz
  change z ∈ V.filter (fun t => k t = k u) at hz
  exact ⟨incl (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

end EhrhartCaps.Nec
