module

public import Proofs.Axis

@[expose] public noncomputable section

namespace Cheeger.Speed.Mini
open Classical Finset Street

def count (w : List Color) : X → List Letter → ℕ
  | _, [] => 0
  | p, a::u => hit w p a + count w (p*step a) u

lemma count_le (w p u) : count w p u ≤ u.length := by
  induction u generalizing p with
  | nil => simp [count]
  | cons a u ih =>
    have e : hit w p a ≤ 1 := by cases a <;> simp [hit]; split <;> norm_num
    rw [count,List.length_cons]
    specialize ih (p*step a)
    omega

lemma count_append (w p u v) :
    count w p (u++v) = count w p u + count w (p * val step u) v := by
  induction u generalizing p with
  | nil => simp [count]
  | cons i u ih => simp only [List.cons_append,count,ih,val_cons,mul_assoc,add_assoc]

def gauge (x : X) (w : List Color) (p : Lamp) :=
  dialDist w.length (coord w x⁻¹) (wheel p x w) (coord w (x⁻¹*p.right))

lemma gauge_step (x w p i) :
    gauge x w (p*gen i) - gauge x w p ≤ (hit w (x⁻¹*p.right) i : ℤ) := by
  cases i with
  | some i =>
    unfold gauge
    rw [move_wheel,right_lane,show @Lane.step Color _ = step from rfl,← mul_assoc]
    exact (dial_lipschitz ..).trans (coord_step ..)
  | none =>
    unfold gauge
    rw [gen,switch_wheel,RegularWreathProduct.mul_right,
      show (button : Lamp).right = 1 from rfl,mul_one]
    have r := coord_range w x⁻¹
    split_ifs with ex ey
    · simp [ex,dial_A _ _ _ r.1,hit]
    · change p.right = x*key w at ey
      simp [ey,dial_B _ _ _ r.2,hit]
    simp [hit]

lemma gauge_word (x w p u) :
    gauge x w (p*val gen u) - gauge x w p ≤ (count w (x⁻¹*p.right) u : ℤ) := by
  induction u generalizing p with
  | nil => simp [count]
  | cons i u ih =>
    have h := gauge_step x w p i
    have q := ih (p*gen i)
    rw [right_lane,show @Lane.step Color _ = step from rfl,← mul_assoc] at q
    rw [val_cons,← mul_assoc,count,Nat.cast_add]
    linarith

theorem single {R T : Policy} {u : List Letter} (h : Bad R T u) :
    ∃ w ∈ T, w ∉ R ∧ ∃ x : X, 4*w.length ≤ u.length + count w x u := by
  obtain ⟨v,hv,s,d⟩ := h
  obtain ⟨w,t,r,x,ne,a,b⟩ := detect s d
  refine ⟨w,t,r,x⁻¹,?_⟩
  rcases Nat.eq_zero_or_pos w.length with l|hw
  · simp [l]
  obtain ⟨c,e⟩ := parity x hw (u++back v)
  rw [b] at c e
  have cost := gauge_word x w 1 (u++back v)
  rw [one_mul,gauge,gauge,a,RegularWreathProduct.one_right,mul_one,
    dial_end c e ne,wheel_one,dial_start,sub_zero,count_append,Nat.cast_add] at cost
  have ub := count_le w (x⁻¹*val step u) (back v)
  rw [back_length] at ub
  omega

end Cheeger.Speed.Mini
