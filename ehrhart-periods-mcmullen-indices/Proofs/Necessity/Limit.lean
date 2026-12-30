module
public import Proofs.Necessity.Old
public import Proofs.Necessity.Clamp
public import Proofs.Necessity.Event
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}

variable {D h j : ℕ}

theorem old_bound (hg : Good V s) (bad : ∀ i ∈ s, ¬ Grid ((h:ℝ) • V i))
    (prio : ∀ i j, Grid ((h:ℝ) • V i) → ¬ Grid ((h:ℝ) • V j) → i < j)
    (pick : ∀ F, Face (convexHull ℝ (Set.range V)) F → j ≤ dim F →
      ∃ i, V i ∈ F ∧ Grid ((h:ℝ) • V i)) : s.card ≤ j := by
  by_contra! gt
  let P := convexHull ℝ (Set.range V)
  have hp := convex_convexHull ℝ (Set.range V)
  have sub (i) (_hi : i ∈ s) : V i ∈ P := subset_convexHull ℝ _ (Set.mem_range_self i)
  have hc : (0:ℝ) < s.card := by exact_mod_cast Nat.zero_lt_of_lt gt
  have ht : ∑ _ ∈ s,(s.card:ℝ)⁻¹ = 1 := by simp [hc.ne']
  let x := ∑ i ∈ s,(s.card:ℝ)⁻¹ • V i
  have hx : x ∈ P := hp.sum_mem (fun _ _ => by positivity) ht sub
  have le := rank_bound (F:=patch P x) hg fun i hi =>
    positive_patch hp sub (fun _ _ => by positivity) ht rfl hi (by positivity)
  obtain ⟨i,hi,gi⟩ := pick _ (patch_face hp hx) (by exact Nat.le_of_lt_succ (gt.trans_le le))
  exact exclude hg (card_pos.mp (Nat.zero_lt_of_lt gt)) (i:=i)
    (fun l hl => prio _ _ gi (bad l hl)) hi

theorem limit (hm : ∀ i, m ≤ i)
    (dgrid : ∀ i, ¬ Grid ((h:ℝ) • V i) → Grid ((D:ℝ) • V i))
    (prio : ∀ i j, Grid ((h:ℝ) • V i) → ¬ Grid ((h:ℝ) • V j) → i < j)
    (pick : ∀ F, Face (convexHull ℝ (Set.range V)) F → j ≤ dim F →
      ∃ i, V i ∈ F ∧ Grid ((h:ℝ) • V i)) :
    Ends (diff D j (diff h (Fintype.card ι+1) (liftNat (L (convexHull ℝ (Set.range V)))))) := by
  let p := fun i => Grid ((h:ℝ) • V i)
  let E := fun i => if p i then h else D
  have he (i) : Grid ((E i:ℝ) • V i) := by
    unfold E; split
    · exact ‹p i›
    exact dgrid i ‹¬p i›
  rw [partition hm E,diff_sum,diff_sum]
  apply Ends.sum
  intro t _
  let T := t.val.filter (fun i => ¬p i)
  let U := t.val.filter p
  have sub : T ⊆ t.val := filter_subset _ _
  have bad (i) (hi : i ∈ T) : ¬ p i := (mem_filter.mp hi).2
  apply clamps_end t.property.1 he (T:=T) (U:=U)
  · ext i; simp [T,U]; tauto
  · exact disjoint_left.mpr fun i hi hu => bad i hi (mem_filter.mp hu).2
  · exact fun i hi => ite_eq_right (bad i hi)
  · exact fun i hi => ite_eq_left (mem_filter.mp hi).2
  · exact old_bound (smaller t.property.1 sub) bad prio pick
  exact (card_le_card (filter_subset _ _)).trans (num t.property.1)

end EhrhartCaps.Nec
