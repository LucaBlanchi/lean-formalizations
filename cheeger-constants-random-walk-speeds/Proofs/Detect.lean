module

public import Proofs.Switch

@[expose] public noncomputable section

namespace Cheeger.Speed.Street
open Classical Finset

variable {C : Type} [Lane C]
lemma endpoint_ne {w : List C} (hw : 0 < w.length) (x : Lane.Point C) : x * Lane.code w ≠ x := by
  intro e
  have t := congrArg Lane.height e
  rw [Lane.add,Lane.path] at t
  omega

lemma parity (x : Lane.Point C) {w : List C} (hw : 0 < w.length) (u : List (Token C)) :
    cbit (wheel (val gen u) x w) = flag (val gen u) x ∧
    xor (wheel (val gen u) x w) = flag (val gen u) (x*Lane.code w) := by
  induction u using List.reverseRecOn with
  | nil => simp [xor,cbit]
  | append_singleton u i ih =>
    rw [val_append,val_cons,val_nil,mul_one]
    cases i with
    | some i => simp only [move_flag,move_wheel]; exact ih
    | none =>
      rw [gen,switch_flag,switch_flag,switch_wheel]
      by_cases a : (val gen u).right = x
      · simp [a,(endpoint_ne hw x).symm,xor_A,ih.1,ih.2]
      by_cases b : (val gen u).right = x*Lane.code w
      · simp [b,endpoint_ne hw x,xor_B,ih.1,ih.2]
      simp only [ite_eq_right a,ite_eq_right b,mul_one]; exact ih

lemma detect {R T : Rules C} {u v : List (Token C)}
    (same : val (letter T) u = val (letter T) v)
    (diff : val (letter R) u ≠ val (letter R) v) :
    ∃ w ∈ T, w ∉ R ∧ ∃ x, wheel (val gen (u ++ back v)) x w ≠ 1 ∧
      (val gen (u ++ back v)).right = 1 ∧ ∀ z, flag (val gen (u ++ back v)) z = 1 := by
  rw [letter_val,letter_val] at same diff
  let p := val gen (u ++ back v)
  have st : clear T p = 1 := by simp [p,same]
  have sr : clear R p ≠ 1 := by simpa [p,mul_inv_eq_one] using diff
  have a : p.right = 1 := congrArg RegularWreathProduct.right st
  have b (z) : flag p z = 1 := congrArg (fun q => flag q z) st
  have d : ∃ x w, wheel (clear R p) x w ≠ 1 := by
    by_contra! h
    exact sr (lamp_ext a b h)
  obtain ⟨x,w,h⟩ := d
  rw [clear_wheel] at h
  split at h
  · contradiction
  next r =>
    refine ⟨w,?_,r,x,h,a,b⟩
    by_contra q
    have e : wheel (clear T p) x w = 1 := by rw [st,wheel_one]
    rw [clear_wheel,ite_eq_right q] at e
    contradiction

lemma remote (x : P) (w : List Color) (u : List Letter) (far : (u.length : ℤ) < |ht x|) :
    cbit (wheel (val gen u) x w) = 1 ∧ rbit (wheel (val gen u) x w) = 1 := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton u i ih =>
    simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at far
    obtain ⟨c,r⟩ := ih (by omega)
    rw [val_append,val_cons,val_nil,mul_one]
    cases i with
    | some i => simp only [move_wheel,c,r,and_self]
    | none =>
      have ne : (val gen u).right ≠ x := by
        intro e
        have h := ht_word 1 u
        rw [one_mul,ht_one,sub_zero,← show (val gen u).right = val move u from val_right u,e] at h
        omega
      rw [gen,switch_wheel,ite_eq_right ne]
      split <;> simp [c,r]

def gauge (x : P) (w : List Color) (p : Lamp) :=
  dialDist (3*w.length) (toll x w 1) (wheel p x w) (toll x w p.right)

lemma gauge_step (x w p i) :
    gauge x w (p*gen i) - gauge x w p ≤ 1 + 2*(hit (ht x) w p.right i : ℤ) := by
  cases i with
  | some i =>
    unfold gauge
    rw [move_wheel,right_lane]
    exact (dial_lipschitz _ _ _ _ _).trans (toll_step _ _ _ _)
  | none =>
    unfold gauge
    rw [gen,switch_wheel,RegularWreathProduct.mul_right,
      show button.right = 1 from rfl,mul_one]
    have r := toll_range x w 1
    split_ifs with ex ey
    · simp [ex,dial_A _ _ _ r.1,hit]
    · change p.right = x*key w at ey
      simp [ey,dial_B _ _ _ r.2,hit]
    simp [hit]

lemma gauge_word (x w p u) :
    gauge x w (p*val gen u) - gauge x w p ≤ u.length + 2*(count (ht x) w p.right u : ℤ) := by
  induction u generalizing p with
  | nil => simp [count]
  | cons i u ih =>
    have step := gauge_step x w p i
    have tail := ih (p*gen i)
    rw [right_lane,show @Lane.step Color _ = move from rfl] at tail
    rw [val_cons,← mul_assoc,count,List.length_cons,Nat.cast_succ,Nat.cast_add]
    linarith

lemma single {R T : Policy} {u v : List Letter} (hv : v.length ≤ u.length)
    (same : val (letter T) u = val (letter T) v)
    (diff : val (letter R) u ≠ val (letter R) v) :
    ∃ w ∈ T, w ∉ R ∧ ∃ h ∈ Icc (-(2*(u.length : ℤ))) (2*u.length),
      6*w.length ≤ 2*u.length + count h w 1 u := by
  obtain ⟨w,t,r,x,ne,a,b⟩ := detect same diff
  cases Nat.eq_zero_or_pos w.length with
  | inl l => exact ⟨w,t,r,0,mem_Icc.mpr (by constructor <;> omega),by omega⟩
  | inr hw =>
    let z := u ++ back v
    have bound : z.length = u.length + v.length := by simp [z]
    obtain ⟨c,e⟩ := parity x hw z
    rw [b] at c e
    have near : |ht x| ≤ (z.length : ℤ) := by
      by_contra! far
      obtain ⟨_,q⟩ := remote x w z far
      change lbit (wheel (val gen z) x w) * rbit (wheel (val gen z) x w) = 1 at e
      rw [q,mul_one] at e
      exact ne (dial_ext c e q)
    refine ⟨w,t,r,ht x,mem_Icc.mpr (abs_le.mp (by omega)),?_⟩
    have cost := gauge_word x w 1 z
    rw [one_mul,gauge,gauge,a,dial_end c e ne,RegularWreathProduct.one_right,
      wheel_one,dial_start,sub_zero] at cost
    have cc : count (ht x) w 1 z = count (ht x) w 1 u + count (ht x) w (1*val move u) (back v) :=
      count_append _ _ _ _ _
    have ub := count_le (ht x) w (1*val move u) (back v)
    rw [back_length] at ub
    omega

end Cheeger.Speed.Street
