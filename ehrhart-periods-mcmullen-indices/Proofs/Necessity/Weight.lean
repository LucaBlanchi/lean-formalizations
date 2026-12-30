module
public import Proofs.Necessity.Read
public import Proofs.Cells
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}

def W (V : J → ι → ℝ) (m : J) (s : Finset J) (E : J → ℕ)
    (A : Finset J) (n : ℤ) : Set (J → ℝ) :=
  {w | Active m s w ∧ ∑ i,w i = (n:ℝ) ∧ Grid (bary V w) ∧ ∀ i ∈ A, Small (E i) m i (w i)}

def size (V : J → ι → ℝ) (m : J) (s : Finset J) (E : J → ℕ) (A : Finset J) : Seq :=
  fun n => (W V m s E A n).ncard

omit [Fintype ι] [LinearOrder J] in
theorem nonneg (hw : w ∈ W V m s E A n) : 0 ≤ n := by
  exact_mod_cast (show (0:ℝ) ≤ n by rw [← hw.2.1]; exact sum_nonneg (fun _ _ => hw.1.1 _))

omit [Fintype ι] [LinearOrder J] in
theorem W_image (hw : w ∈ W V m s E A n) :
    bary V w ∈ points (convexHull ℝ (Set.range V)) n.toNat := by
  apply cell_sub m s ∅ V n.toNat (D := 1)
  exact ⟨hw.2.2.1,w,⟨hw.1,by rw [hw.2.1,← Int.cast_natCast,Int.toNat_of_nonneg (nonneg hw)],
    by simp⟩,rfl⟩

omit [Fintype ι] in
theorem W_inj (hg : Good V s) : Set.InjOn (bary V) (W V m s E A n) := by
  intro w hw v hv h
  exact hg.unique hg hv.1 hw.1 (hw.2.1.trans hv.2.1.symm) h

theorem finite (hg : Good V s) : (W V m s E A n).Finite := by
  apply Set.Finite.of_finite_image _ (W_inj hg)
  exact (finite_points ((Set.finite_range V).isCompact_convexHull ℝ) _).subset
    (Set.image_subset_iff.mpr fun _ hw => W_image hw)

omit [Fintype ι] in
theorem split (hi : i ∈ s) (ha : i ∉ A) (he : Grid ((E i:ℝ) • V i)) :
    W V m s E A n =
      (· + Pi.single i (E i:ℝ)) '' W V m s E A (n-E i) ∪ W V m s E (insert i A) n := by
  ext w
  constructor
  · intro hw
    by_cases h : Small (E i) m i (w i)
    · exact .inr ⟨hw.1,hw.2.1,hw.2.2.1,by simpa using And.intro h hw.2.2.2⟩
    refine .inl ⟨w - Pi.single i (E i:ℝ),⟨hw.1.unshift hi h,?_,?_,?_⟩,sub_add_cancel _ _⟩
    · simp [sum_sub_distrib, hw.2.1,Pi.single_apply]
    · rw [bary_unshift]; exact hw.2.2.1.sub he
    · intro j hj
      have ne : j ≠ i := fun e => ha (e ▸ hj)
      simpa [Pi.single_apply,ne] using hw.2.2.2 _ hj
  · rintro (⟨v,hv,rfl⟩|hw)
    · refine ⟨(hv.1.shift hi).1,?_,?_,?_⟩
      · simp [sum_add_distrib,hv.2.1,Pi.single_apply]
      · rw [bary_shift]; exact hv.2.2.1.add he
      · intro j hj
        have ne : j ≠ i := fun e => ha (e ▸ hj)
        simpa [Pi.single_apply,ne] using hv.2.2.2 _ hj
    exact ⟨hw.1,hw.2.1,hw.2.2.1,fun j hj => hw.2.2.2 _ (mem_insert_of_mem hj)⟩

theorem recur (hg : Good V s) (hi : i ∈ s) (ha : i ∉ A) (he : Grid ((E i:ℝ) • V i)) :
    Δ (E i) (size V m s E A) = size V m s E (insert i A) := by
  ext n
  have hd : Disjoint ((· + Pi.single i (E i:ℝ)) '' W V m s E A (n-E i))
      (W V m s E (insert i A) n) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,hw,rfl⟩ hv
    exact (hw.1.shift hi).2 (hv.2.2.2 i (mem_insert_self _ _))
  rw [Δ,size,split hi ha he,Set.ncard_union_eq hd ((finite hg).image _) (finite hg),
    Set.ncard_image_of_injective _ (fun _ _ h => add_right_cancel h),Nat.cast_add,size,size]
  ring

end EhrhartCaps.Nec
