module

public import Proofs.Persistent.Floor
import Mathlib.Tactic.Positivity

/-! Encode all but one of the long operands by bounded integers.
The odd endpoint fixes the remaining distance up to bounded error. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B d n N j h i : ℕ} {a : Trace B} {z : Mask}

def cap (N d : ℕ) := N+d+2^(6*d)
abbrev DataSlots (N d : ℕ) := Fin (d-1) → Fin (cap N d +1)
abbrev Select (d : ℕ) := Fin (6*d) → Fin (threshold d +1) ⊕ Fin (d-1)

def readSlot (s : Select d) (v : DataSlots N d) (e : ℕ) :=
  if p : e < 6*d then (s ⟨e,p⟩).elim Fin.val (fun i => (v i).val) else 0

lemma encode_slots (b : B ≤ 6*d) (_m : z ∈ paths a B)
    (hi : dist a z ≤ cap N d) (max : ∀ y ∈ paths a B, dist a y ≤ dist a z)
    (num : (long a (threshold d) B).card ≤ d) (f : i ∈ long a (threshold d) B) :
    ∃ s : Select d, ∃ v : DataSlots N d,
      ∀ y ∈ paths a B, ∀ e ∈ y, e ≠ i → readSlot s v e = a.q e := by
  let S := (long a (threshold d) B).erase i
  have t : S.card ≤ d-1 := by unfold S;rw [card_erase_of_mem f];omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin (d-1)) by simpa using t)
  let cl (e : ℕ) : Fin (cap N d +1) := ⟨min (a.q e) (cap N d),by omega⟩
  let v : DataSlots N d := fun k =>
    if h : ∃ x, u x = k then cl h.choose else ⟨0,by omega⟩
  have read (x : ↥S) : v (u x) = cl x := by
    have h : ∃ y, u y = u x := ⟨_,rfl⟩
    unfold v
    rw [dite_eq_left h,u.injective h.choose_spec]
  let s : Select d := fun e => if h : e.val ∈ S then .inr (u ⟨e.val,h⟩) else
    .inl ⟨min (a.q e.val) (threshold d),by omega⟩
  refine ⟨s,v,?_⟩
  intro y hy e he d'
  have l := (mem_paths.mp hy).lt he
  have eq := lt_of_lt_of_le l b
  rw [readSlot,dite_eq_left eq]
  unfold s
  by_cases a' : e ∈ S
  · rw [dite_eq_left a']
    have bound : a.q e ≤ cap N d :=
      (single_le_sum (f:=a.q) (fun _ _ => Nat.zero_le _) he).trans ((max _ hy).trans hi)
    simp [read,cl,min_eq_left bound]
  have low : a.q e ≤ threshold d := le_of_not_gt fun g =>
    a' (mem_erase.mpr ⟨d',mem_long.mpr ⟨l,g⟩⟩)
  rw [dite_eq_right a']
  simp [min_eq_left low]

def fixSlot (s : Select d) (v : DataSlots N d) (z : Mask) (i H e : ℕ) :=
  if e=i then H - ∑ u ∈ z.erase i, readSlot s v u else readSlot s v e

lemma all_slots (b : B ≤ 6*d) (m : z ∈ paths a B)
    (hi : dist a z ≤ cap N d) (max : ∀ y ∈ paths a B, dist a y ≤ dist a z)
    (num : (long a (threshold d) B).card ≤ d) (f : i ∈ long a (threshold d) B)
    (u : i ∈ z) :
    ∃ s : Select d, ∃ v : DataSlots N d,
      ∀ y ∈ paths a B, ∑ e ∈ y, fixSlot s v z i (dist a z) e = dist a y := by
  obtain ⟨s,v,h⟩ := encode_slots b m hi max num f
  have t : ∑ e ∈ z.erase i, readSlot s v e = ∑ e ∈ z.erase i, a.q e :=
    sum_congr rfl fun _ g => h _ m _ (mem_erase.mp g).2 (mem_erase.mp g).1
  refine ⟨s,v,fun y hy => sum_congr rfl fun e he => ?_⟩
  unfold fixSlot
  split
  · rename_i eq
    rw [eq,t,dist,←add_sum_erase _ _ u,Nat.add_sub_cancel]
  exact h _ hy _ he (by assumption)

end ChainLengths.Gains
