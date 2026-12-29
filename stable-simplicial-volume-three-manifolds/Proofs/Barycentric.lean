module

public import Proofs.Joint
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace JSJLocal

noncomputable section

open Metric Topology Filter Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {I α : Type*} [TopologicalSpace α] {u : α}
    {w : I → α → ℝ} {f : I → α → Cusp K}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[ext] theorem cusp_ext {x y : Cusp K} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

def bary (b : Cusp K) (hk : Convex ℝ K) (w : I → α → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (f : I → α → Cusp K) (s : Finset I) (a : α) : Cusp K :=
  if h : 0 < ∑ i ∈ s, w i a then
    ⟨s.centerMass (fun i => w i a) (fun i => (f i a).val),
      hk.centerMass_mem (fun i _ => hw i a) h (fun i _ => (f i a).mem)⟩
  else b

theorem bary_at (b : Cusp K) (hk : Convex ℝ K) (hK : K ⊆ closedBall (0:E) 1)
    (hw : ∀ i a, 0 ≤ w i a) (hc : ∀ i, ContinuousAt (w i) u)
    (hf : ∀ i, ContinuousAt (f i) u)
    (s : Finset I) (hs : 0 < ∑ i ∈ s, w i u) :
    ContinuousAt (bary b hk w hw f s) u := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have he : ∃ j ∈ s, 0 < w j u := by
      by_contra! h
      exact hs.not_ge (sum_nonpos h)
    obtain ⟨j,hj,hpos⟩ := he
    by_cases h : s = {j}
    · subst s
      apply (hf j).congr
      filter_upwards [continuousAt_const.eventually_lt (hc j) hpos] with a ha
      apply cusp_ext
      simp [bary,ha]
      exact (centerMass_singleton (w := fun i => w i a) j (fun i => (f i a).val) ha.ne').symm
    have hh : 1 < s.card := by
      have := card_pos.mpr (show s.Nonempty from ⟨j,hj⟩)
      by_contra! hc'
      obtain ⟨i,hi⟩ := card_eq_one.mp (show s.card = 1 by omega)
      subst s
      have := mem_singleton.mp hj
      exact h (by rw [this])
    obtain ⟨i,hi,hij⟩ := exists_mem_ne hh j
    let r := s.erase i
    let d := fun a => ∑ j ∈ r, w j a
    have hr : 0 < d u := sum_pos' (fun k _ => hw k u)
      ⟨j,mem_erase.mpr ⟨Ne.symm hij,hj⟩,hpos⟩
    have hd : ContinuousAt d u := by
      unfold d
      exact tendsto_finsetSum (f := w) (a := fun j => w j u) r (fun j _ => hc j)
    let t := fun a => w i a / (w i a + d a)
    have ht : ContinuousAt t u := (hc i).div ((hc i).add hd)
      (add_pos_of_nonneg_of_pos (hw i u) hr).ne'
    have h01 (a) : t a ∈ Set.Icc (0:ℝ) 1 := by
      have hh' : 0 ≤ d a := sum_nonneg (fun j _ => hw j a)
      exact ⟨div_nonneg (hw i a) (add_nonneg (hw i a) hh'),
        div_le_one_of_le₀ (le_add_of_nonneg_right hh') (add_nonneg (hw i a) hh')⟩
    let g := bary b hk w hw f r
    let y := fun a => (⟨mix (g a).val (f i a).val (t a),
      hk (g a).mem (f i a).mem (sub_nonneg.mpr (h01 a).2) (h01 a).1 (sub_add_cancel _ _)⟩ : Cusp K)
    have hy : ContinuousAt y u := mixed_continuousAt hK (ih r (erase_ssubset hi) hr)
      (hf i) ht h01 (fun _ => rfl)
    apply hy.congr
    filter_upwards [continuousAt_const.eventually_lt hd hr] with a ha
    apply cusp_ext
    have hd' : d a > 0 := ha
    have ht' : 1 - t a = d a / (w i a + d a) := by
      unfold t
      have hn := add_pos_of_nonneg_of_pos (hw i a) hd'
      rw [one_sub_div hn.ne', add_sub_cancel_left]
    have hi' : i ∉ r := notMem_erase _ _
    have hex : insert i r = s := insert_erase hi
    have hs' : 0 < ∑ j ∈ s, w j a := by
      rw [← hex, sum_insert hi']
      exact add_pos_of_nonneg_of_pos (hw i a) hd'
    have heq := centerMass_insert (w := fun j => w j a) i r (fun j => (f j a).val) hi' hd'.ne'
    rw [hex,add_comm] at heq
    unfold y g mix bary
    unfold d at hd'
    simp only [dite_eq_left hs', dite_eq_left hd', ht']
    exact heq.symm

end
end JSJLocal
