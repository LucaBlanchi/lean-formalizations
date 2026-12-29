module

public import Proofs.Shadow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A long run of squares whose interior entries are never used by the suffix. -/
@[expose] public section
namespace AMC
open Finset

variable {a : ℕ → ℕ} {r i c d : ℕ}

def exceptional (a : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  (range r).filter (fun i => a (i+1) ≠ a i ^ 2)

theorem Chain.exception_count (h : Chain a r) {δ : ℝ} (hd : 0 < δ)
    (hend : δ ≤ scale a r) (hi : i ≤ r) :
    ((exceptional a i).card : ℝ) * δ ≤ 4*((1 - mass a i) + (1 - mass a (i-1))) := by
  induction i with
  | zero => simp [exceptional, mass, high, scale, h.1]
  | succ i ih =>
    have prev := ih (by omega)
    rw [Nat.add_sub_cancel]
    by_cases ne : a (i+1) = a i^2
    · have eq : exceptional a (i+1) = exceptional a i := by
        unfold exceptional
        rw [range_add_one,filter_insert,ite_eq_right (not_not.mpr ne)]
      rw [eq]
      linarith [h.mass_mono (show i-1 ≤ i+1 by omega) hi]
    have hv : δ ≤ mass a (i-1) := by
      have bound : scale a r ≤ mass a r :=
        div_le_div_of_nonneg_right (lg_mono (h.pos le_rfl) (le_high le_rfl)) (by positivity)
      exact hend.trans (bound.trans (h.mass_mono (by omega) le_rfl))
    have hc : ((exceptional a (i+1)).card : ℝ) ≤ ((exceptional a i).card : ℝ) + 1 := by
      unfold exceptional
      rw [range_add_one,filter_insert,ite_eq_left ne]
      exact_mod_cast card_insert_le _ _
    linarith [mul_le_mul_of_nonneg_right hc hd.le, h.mass_step2 hi ne]

theorem Chain.few (h : Chain a r) {δ : ℝ} (hd : 0 < δ)
    (hend : δ ≤ scale a r) {B : ℕ} (hB : 8 < B * δ) :
    (exceptional a r).card ≤ B := by
  have pos (j : ℕ) : 0 ≤ mass a j :=
    div_nonneg (lg_nonneg ((by decide : 0 < 2).trans_le (high_two a j))) (by positivity)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_right _ hd
  linarith [pos r,pos (r-1),h.exception_count hd hend (le_refl r)]

/-- On [d,c] the chain only squares. Later operations can be represented
without referencing any register strictly between d and c. -/
def Quiet (a : ℕ → ℕ) (r d c : ℕ) : Prop :=
  (∀ i, d ≤ i → i < c → a (i+1) = a i ^ 2) ∧
  ∀ i, c ≤ i → i < r → ∃ j ≤ i, ∃ k ≤ i,
    (j ≤ d ∨ c ≤ j) ∧ (k ≤ d ∨ c ≤ k) ∧ (a (i+1) = a j + a k ∨ a (i+1) = a j * a k)

theorem Chain.marked (h : Chain a r) :
    ∃ S : Finset ℕ, S.card ≤ 3*(exceptional a r).card ∧
      ∀ d c : ℕ, c ≤ r → (∀ i, d ≤ i → i < c → i ∉ S) → Quiet a r d c := by
  have inst (i : ℕ) : ∃ j k, i < r → j ≤ i ∧ k ≤ i ∧
      (a (i+1) = a j + a k ∨ a (i+1) = a j * a k) := by
    by_cases hi : i < r
    · obtain ⟨j,hj,k,hk,e⟩ := h.2 i hi
      exact ⟨j,k,fun _ => ⟨hj,hk,e⟩⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose p q he using inst
  let S := exceptional a r
  refine ⟨S ∪ S.image p ∪ S.image q,?_,?_⟩
  · have := card_union_le (S ∪ S.image p) (S.image q)
    have := card_union_le S (S.image p)
    have hp : (S.image p).card ≤ S.card := card_image_le
    have hq : (S.image q).card ≤ S.card := card_image_le
    change _ ≤ 3*S.card
    omega
  intro d c hc hno
  constructor
  · intro j hd hj
    by_contra ne
    exact hno j hd hj (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_range.mpr (by omega),ne⟩)))
  intro i hci hi
  by_cases es : a (i+1) = a i ^ 2
  · exact ⟨i,le_rfl,i,le_rfl,.inr hci,.inr hci,.inr (es.trans (sq _))⟩
  have hmem : i ∈ S := mem_filter.mpr ⟨mem_range.mpr hi,es⟩
  obtain ⟨hp,hq,e⟩ := he i hi
  refine ⟨_,hp,_,hq,?_,?_,e⟩
  · by_contra! h
    exact hno (p i) h.1.le h.2
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem p hmem)))
  · by_contra! h
    exact hno (q i) h.1.le h.2 (mem_union_right _ (mem_image_of_mem q hmem))

def required (C : ℕ) : ℕ → ℕ → ℕ
  | 0,k => k+(k+C+4)
  | b+1,k => required C b (k+(k+C+4))

theorem quiet_gap {C K k B : ℕ} (hr : required C B k + K ≤ r)
    (S : Finset ℕ) (hS : S.card ≤ B) :
    ∃ d c : ℕ, K ≤ d ∧ c+k ≤ r ∧ d+(r-c+C+4) ≤ c ∧
      ∀ i, d ≤ i → i < c → i ∉ S := by
  induction B generalizing k S with
  | zero =>
    rw [required] at hr
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
    exact ⟨K,r-k,by omega,by omega,by omega,by simp⟩
  | succ b ih =>
    rw [required] at hr
    by_cases gap : ∃ i ∈ S, r-(k+(k+C+4)) ≤ i ∧ i < r-k
    · obtain ⟨i,hi,hl,_⟩ := gap
      obtain ⟨d,c,hd,hc,len,hgap⟩ := ih hr (S.erase i) (by rw [card_erase_of_mem hi]; omega)
      exact ⟨d,c,hd,by omega,len,fun j hj hlt hm =>
        hgap j hj hlt (mem_erase.mpr ⟨by omega,hm⟩)⟩
    have mono (m l : ℕ) : l ≤ required C m l := by
      induction m generalizing l with
      | zero => rw [required]; omega
      | succ m ih => rw [required]; exact (Nat.le_add_right _ _).trans (ih _)
    have := mono b (k+(k+C+4))
    exact ⟨r-(k+(k+C+4)),r-k,by omega,by omega,by omega,fun i hi hi' h =>
      gap ⟨i,h,hi,hi'⟩⟩

theorem Quiet.propagate (h : Quiet a r d c) {i : ℕ} (hd : d ≤ i) (hi : i ≤ c)
    (hp : PowerTwo (a i)) : PowerTwo (a c) ∧ a i ≤ a c := by
  have aux (j : ℕ) (hj : i ≤ j) (hj' : j ≤ c) :
      PowerTwo (a j) ∧ a i ≤ a j := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨hp,le_rfl⟩
    | succ j hj ih =>
      obtain ⟨p,le⟩ := ih (by omega)
      rw [h.1 j (by omega) hj']
      exact ⟨p.sq,le.trans (Nat.le_self_pow (by decide) _)⟩
  exact aux _ hi le_rfl

end AMC
