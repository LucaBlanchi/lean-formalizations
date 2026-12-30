module
public import Proofs.Necessity.Avoid
public import Proofs.Necessity.Old
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

variable {F : Set (ι → ℝ)}
omit [Fintype ι] in
theorem convex_support {x : ι → ℝ} (ha : Active m s w)
    (ht : ∑ i,w i = 1) (he : bary V w = x) (hw : w m = 0) :
    (s.erase m).Nonempty ∧ x ∈ convexHull ℝ (V '' (s.erase m:Set J)) := by
  have off (i) (hi : i ∉ s.erase m) : w i = 0 := by
    by_cases h : i = m
    · exact h.symm ▸ hw
    exact le_antisymm (le_of_not_gt fun p => hi (mem_erase.mpr ⟨h,(ha.2 i).mpr (.inr p)⟩)) (ha.1 i)
  have ht' : ∑ i ∈ s.erase m,w i = 1 := by
    rw [sum_subset (subset_univ _) (fun i _ hi => off i hi),ht]
  have sub (i) (hi : i ∈ s.erase m) : V i ∈ convexHull ℝ (V '' (s.erase m:Set J)) :=
    subset_convexHull ℝ _ ⟨i,hi,rfl⟩
  have h := (convex_convexHull _ _).sum_mem (fun i _ => ha.1 i) ht' sub
  rw [sum_subset (subset_univ _) (fun i _ hi => by rw [off i hi,zero_smul])] at h
  rw [← he]
  refine ⟨?_,h⟩
  by_contra hn
  simp [not_nonempty_iff_eq_empty.mp hn] at ht'

theorem top_cell (hm : ∀ i, m ≤ i) (dim_eq : Fintype.card ι = d+1)
    (hf : Face (convexHull ℝ (Set.range V)) F) (df : dim F = d) (ngo : V m ∉ F) :
    ∃ s : Finset J, Good V s ∧ m ∈ s ∧ s.card = d+2 ∧ ∀ i ∈ s.erase m, V i ∈ F := by
  obtain ⟨x,hx,max⟩ := generic V hf.2.1 hf.1
  obtain ⟨v,hv,ht,he⟩ := weights (hf.2.2.subset hx)
  obtain ⟨s,hg,hms,w,ha,hs,hw⟩ := Good.exists_active hm V 1 x hv (by simpa) he
  rw [Nat.cast_one] at hs
  have sub (i) (hi : 0 < w i) : V i ∈ F :=
    positive_face hf (convex_convexHull _ _) hx (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
      (fun i _ => ha.1 i) hs hw (mem_univ i) hi
  have wz : w m = 0 := le_antisymm (le_of_not_gt (fun e => ngo (sub m e))) (ha.1 m)
  have inc (i) (hi : i ∈ s.erase m) := sub i (((ha.2 i).mp (mem_erase.mp hi).2).resolve_left (mem_erase.mp hi).1)
  obtain ⟨hn,hc⟩ := convex_support ha hs hw wz
  have lb := max _ hn inc hc
  have ne := hn.to_subtype
  have e := (independent (smaller hg (erase_subset m s))).finrank_vectorSpan_add_one
  have re : Set.range (fun i : ↥(s.erase m) => V i) = V '' (s.erase m:Set J) := by ext;simp [and_comm]
  rw [re,Fintype.card_coe,card_erase_of_mem hms] at e
  unfold dim at lb
  rw [direction_affineSpan ℝ (V '' (s.erase m:Set J))] at lb
  change dim F ≤ _ at lb
  have ub := num hg
  exact ⟨s,hg,hms,by omega,inc⟩

end EhrhartCaps.Nec
