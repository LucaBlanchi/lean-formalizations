module
public import Proofs.Necessity.Limit
public import Mathlib.Data.Prod.Lex
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}
variable {r h k : ℕ}

variable {J : Type} [Fintype J]

@[instance_reducible] def priority (a : J → Prop) : LinearOrder J :=
  LinearOrder.lift' (fun i => toLex ((if a i then 0 else 1 : ℕ),Fintype.equivFin J i))
    (fun _ _ h => (Fintype.equivFin J).injective (congrArg (fun t => (ofLex t).2) h))

theorem prefers (a : J → Prop) (i j : J) (hi : a i) (hj : ¬ a j) :
    letI := priority a
    i < j := by
  let k := fun i => toLex ((if a i then 0 else 1 : ℕ),Fintype.equivFin J i)
  change k i < k j
  exact Prod.Lex.left _ _ (by simp [hi,hj])

theorem order_bound [Fintype ι] {j : ℕ} (hp : Polytope P D) (hne : P.Nonempty)
    (hh : 0 < h) (hit : ∀ F, Face P F → j ≤ dim F → Hits F h) :
    Ends (diff D j (diff h (Fintype.card ι+1) (liftNat (L P)))) := by
  let Y := {y ∈ P | Grid ((h:ℝ) • y)}
  have fin : Y.Finite := by
    refine Set.Finite.of_finite_image (f:=fun y => (h:ℝ) • y) ((finite_points hp.compact h).subset ?_)
      (smul_right_injective _ (Nat.cast_ne_zero.mpr hh.ne')).injOn
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hy.2,y,hy.1,rfl⟩
  obtain ⟨V,hP,hV⟩ := hp
  let T := V ∪ fin.toFinset
  let W : ↥T → ι → ℝ := Subtype.val
  have he : Set.range W = (T:Set (ι → ℝ)) := by ext; simp [W]
  have hw : P = convexHull ℝ (Set.range W) := by
    rw [he]
    refine Set.Subset.antisymm (hP.le.trans (convexHull_mono (fun _ hz => mem_union_left _ hz)))
      (convexHull_min ?_ (by rw [hP];exact convex_convexHull _ _))
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact hP.ge (subset_convexHull ℝ (V:Set (ι → ℝ)) hz)
    exact (fin.mem_toFinset.mp hz).1
  let a := fun i => Grid ((h:ℝ) • W i)
  let ord := priority a
  obtain ⟨z,hz⟩ := hne
  have hn : V.Nonempty := by
    by_contra e
    simp [hP,not_nonempty_iff_eq_empty.mp e] at hz
  let m := (univ : Finset ↥T).min' ⟨⟨hn.choose,mem_union_left _ hn.choose_spec⟩,mem_univ _⟩
  rw [hw]
  refine limit (m:=m) (fun i => min'_le _ _ (mem_univ i)) ?_ (prefers a) ?_
  · intro i hi
    rcases mem_union.mp i.property with hv|hy
    · exact hV i hv
    exact (hi (fin.mem_toFinset.mp hy).2).elim
  · intro F hf hl
    rw [← hw] at hf
    obtain ⟨u,hu,gu⟩ := hit F hf hl
    exact ⟨⟨u,mem_union_right _ (fin.mem_toFinset.mpr ⟨hf.2.2.subset hu,gu⟩)⟩,hu,gu⟩

end EhrhartCaps.Nec
