module

public import Proofs.Rows

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {S : Finset V} {f g e : Perm V → ℝ} {a b r : V}

def orient (x : ℝ) (i j : V) : ℝ :=
  if x = 0 then if Fintype.equivFin V i < Fintype.equivFin V j then 1 else -1
  else if x < 0 then -1 else 1

omit [DecidableEq V] in
theorem orient_value (x : ℝ) (i j : V) : orient x i j = 1 ∨ orient x i j = -1 := by
  unfold orient
  split_ifs <;> simp

omit [DecidableEq V] in
theorem orient_flip (x : ℝ) (i j : V) (hne : i ≠ j) : orient (-x) j i = -orient x i j := by
  have n := (Fintype.equivFin V).injective.ne hne
  rcases lt_trichotomy x 0 with h|h|h
  · simp [orient,h,h.ne,h.not_gt]
  · rcases lt_or_gt_of_ne n with ij|ij <;> simp [orient,ij,ij.not_gt,h]
  · simp [orient,h,h.ne',h.not_gt]

omit [DecidableEq V] in
theorem orient_prod (x : ℝ) (i j : V) : x * orient x i j = |x| := by
  unfold orient
  by_cases z : x = 0
  · simp [z]
  by_cases n : x < 0
  · simp [z,n,abs_of_neg n]
  · simp [z,n,abs_of_nonneg (le_of_not_gt n)]

/-- The triple uses slots r, a and b, forgetting r in the pivot average. -/
def tour (P : Finset V) (r a b : V) (f : Perm V → ℝ) (σ : Perm V) :=
  orient (pivot P r f σ) (σ a) (σ b)

theorem tour_reads (hf : Face S f) (a : V) (hb : b ∈ S) (br : b ≠ r) :
    Reads (insert a (insert r Sᶜ)) a (tour (insert r Sᶜ) r a b f) := by
  intro σ τ sa k
  have h (i) (hi : i ∉ insert r Sᶜ) : σ i = τ i := by
    by_cases v : i = a
    · rw [v, sa]
    · exact k i (by simp [v,hi])
  unfold tour
  rw [(hf.reads r).pivot_local (mem_insert_self _ _) _ _ h, sa, h b (by simp [br,hb])]

theorem tour_flip (hf : Face S f) (ha : a ∈ S) (hb : b ∈ S)
    (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b) (σ : Perm V) :
    tour (insert r Sᶜ) r a b f (σ * swap a b) = -tour (insert r Sᶜ) r a b f σ := by
  have h : pivot (insert r Sᶜ) r f (σ * swap a b) = - pivot (insert r Sᶜ) r f σ := by
    unfold pivot
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have ia := (ne_of_mem_of_not_mem hi (show a ∉ insert r Sᶜ by simp [ar,ha]))
    have ib := (ne_of_mem_of_not_mem hi (show b ∉ insert r Sᶜ by simp [br,hb]))
    rw [mul_assoc, mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne ar.symm br.symm,
      swap_apply_of_ne_of_ne ia ib, ← mul_assoc, hf.alt _ a b ha hb ab]
  unfold tour
  rw [h, Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right,
    orient_flip _ _ _ (σ.injective.ne ab)]

theorem tour_invariant (hf : Face S f) (ha : a ∈ S) (hb : b ∈ S)
    (ar : a ≠ r) (br : b ≠ r) (i : V) (hi : i ∈ insert r Sᶜ) :
    shift r i (tour (insert r Sᶜ) r a b f) = tour (insert r Sᶜ) r a b f := by
  have ai : a ≠ i := (ne_of_mem_of_not_mem hi (show a ∉ insert r Sᶜ by simp [ar,ha])).symm
  have bi : b ≠ i := (ne_of_mem_of_not_mem hi (show b ∉ insert r Sᶜ by simp [br,hb])).symm
  ext σ
  have s := congrFun ((hf.reads r).pivot_swap (mem_insert_self _ _) r i (mem_insert_self _ _) hi) σ
  unfold shift at s
  unfold shift tour
  rw [s, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne ar ai, swap_apply_of_ne_of_ne br bi]

theorem pivot_l1 (hf : Face S f) (hg : Face (insert r Sᶜ) g) (hr : r ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (ar : a ≠ r) (br : b ≠ r) :
    (Fintype.card (Perm V) : ℝ) * |cup f g| ≤ pair f (tour (insert r Sᶜ) r a b f) := by
  let P := insert r Sᶜ
  let F := pivot P r f
  let u := tour P r a b f
  have h : |pair F (twist g)| ≤ pair F u := by
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun σ _ => ?_)
    change |F σ * twist g σ| ≤ F σ * orient (F σ) (σ a) (σ b)
    rw [orient_prod, abs_mul, twist_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg.bound σ)
  unfold F u P at h
  rw [pivot_cup hr hg, pivot_pair (tour_invariant hf ha hb ar br),
    mul_assoc, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_insert_self _ _⟩))

end
end ProductVolume
