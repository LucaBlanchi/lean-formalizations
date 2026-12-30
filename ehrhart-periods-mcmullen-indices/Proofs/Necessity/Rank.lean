module
public import Proofs.Necessity.Weight
public import Proofs.Indices
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}

omit [Fintype ι] in
theorem independent (hg : Good V s) :
    AffineIndependent ℝ (fun i : ↥s => V i) := by
  rw [affineIndependent_iff_of_fintype]
  intro w ht hb
  rw [weightedVSub_eq_linear_combination _ ht] at hb
  let v : J → ℝ := fun i => if hi : i ∈ s then w ⟨i,hi⟩ else 0
  have off : ∀ i ∉ s, v i = 0 := by intro i hi; simp [v,hi]
  have vt : ∑ i,v i = 0 := by
    rw [← sum_subset (subset_univ s) (fun i _ hi => off i hi),← sum_coe_sort]
    simpa [v] using ht
  have vb : bary V v = 0 := by
    rw [bary,← sum_subset (subset_univ s) (fun i _ hi => by rw [off i hi,zero_smul]),← sum_coe_sort]
    simpa [v] using hb
  have eq : v = 0 := by
    by_contra hn
    rcases better_alt v hn with h|h
    · exact hg v vt vb (fun i hi => (off i hi).ge) h
    · exact hg (-v) (by simp [vt]) (by simpa [bary] using congrArg Neg.neg vb)
        (fun i hi => by simp [off i hi]) h
  intro i
  simpa [v] using congrFun eq i.val

omit [Fintype ι] in
theorem smaller {T : Finset J} (hg : Good V s) (ht : T ⊆ s) : Good V T :=
  fun d a b c => hg d a b (fun i hi => c i (fun h => hi (ht h)))

theorem rank_bound {F : Set (ι → ℝ)} (hg : Good V s) (sub : ∀ i ∈ s, V i ∈ F) :
    s.card ≤ dim F + 1 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have := hs.to_subtype
  have h := (independent hg).finrank_vectorSpan_add_one
  rw [Fintype.card_coe] at h
  rw [← h,dim,direction_affineSpan]
  exact Nat.add_le_add_right (Submodule.finrank_mono (vectorSpan_mono ℝ
    (Set.range_subset_iff.mpr fun (i : ↥s) => sub i i.property))) _

theorem num (hg : Good V s) : s.card ≤ Fintype.card ι + 1 := by
  refine (rank_bound (F := Set.univ) hg (by simp)).trans (Nat.add_le_add_right ?_ _)
  simpa [dim] using (affineSpan ℝ (Set.univ : Set (ι → ℝ))).direction.finrank_le

end EhrhartCaps.Nec
