module
public import Proofs.Necessity.Weight
public import Mathlib.Analysis.Convex.Combination
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}

omit [LinearOrder J] [Fintype ι] in
theorem weights {x : ι → ℝ} (h : x ∈ convexHull ℝ (Set.range V)) :
    ∃ w, (∀ i, 0 ≤ w i) ∧ ∑ i,w i = 1 ∧ bary V w = x := by
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,ht,rfl⟩ := h
  refine ⟨fun i => if i ∈ s then w i else 0, fun i => by dsimp only; split; exact hw _ ‹_›; exact le_rfl, ?_, ?_⟩
  · simpa [← sum_filter] using ht
  · rw [affineCombination_eq_linear_combination _ _ _ ht]
    simp [bary,ite_smul]

abbrev Cells (V : J → ι → ℝ) (m : J) := {s : Finset J // Good V s ∧ m ∈ s}

theorem partition (hm : ∀ i, m ≤ i) (E : J → ℕ) :
    liftNat (L (convexHull ℝ (Set.range V))) =
      ∑ s : Cells V m, size V m s.val E ∅ := by
  funext n
  rw [Finset.sum_apply]
  by_cases hn : n < 0
  · rw [liftNat, ite_eq_left hn]
    symm
    apply sum_eq_zero
    intro s _
    have : W V m s.val E ∅ n = ∅ := Set.eq_empty_of_forall_notMem fun _ hw => hn.not_ge (nonneg hw)
    simp [size,this]
  rw [liftNat,ite_eq_right hn]
  let U (s : Cells V m) := bary V '' (W V m s.val E ∅ n)
  have hu : points (convexHull ℝ (Set.range V)) n.toNat = ⋃ s, U s := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,rfl⟩
      obtain ⟨w,hw,ht,rfl⟩ := weights hy
      let v := fun i => (n.toNat:ℝ) * w i
      have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg (by positivity) (hw i)
      have ht' : ∑ i,v i = (n.toNat:ℝ) := by simp [v,← mul_sum,ht]
      have he : bary V v = (n.toNat:ℝ) • bary V w := by simp [bary,v,mul_smul,smul_sum]
      obtain ⟨s,hg,hms,u,ha,hs,hu⟩ := Good.exists_active hm V _ _ hv ht' he
      refine Set.mem_iUnion.mpr ⟨⟨s,hg,hms⟩,u,⟨ha,?_,hu.symm ▸ hx,by simp⟩,hu⟩
      rw [hs,← Int.cast_natCast,Int.toNat_of_nonneg (le_of_not_gt hn)]
    · intro hx
      obtain ⟨s,w,hw,rfl⟩ := Set.mem_iUnion.mp hx
      exact W_image hw
  have hd : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j hne
    rw [Set.disjoint_left]
    rintro x ⟨w,hw,rfl⟩ ⟨v,hv,he⟩
    have eq := i.property.1.unique j.property.1 hw.1 hv.1 (hv.2.1.trans hw.2.1.symm) he
    subst v
    exact hne (Subtype.ext (Finset.ext fun k => (hw.1.2 k).trans (hv.1.2 k).symm))
  rw [L,hu,Set.ncard_iUnion_of_finite (fun i => (finite i.property.1).image _) hd,
    finsum_eq_sum_of_fintype,Nat.cast_sum]
  exact sum_congr rfl fun s _ => by rw [size,(W_inj s.property.1).ncard_image]

end EhrhartCaps.Nec
