module

public import Proofs.Detect

@[expose] public noncomputable section

namespace Cheeger.Speed.Street
open Classical RegularWreathProduct

variable {C : Type} [Lane C]
/-- The state remembers whether the distant switch has been visited
under the conjugating reflection. Its potential can then count the
trip back as well as the trip out. -/
def price (n : ℤ) (p : Dial) (h : ℤ) :=
  if rbit p = 1 then h + if cbit p = 1 then 0 else 1
  else 2*n - h + if cbit p = 1 then 3 else 2

def bill (w : List C) (p : Village C) := price w.length (wheel p 1 w) (Lane.height p.right)

lemma bill_step (w : List C) (p i) : bill w (p*gen i) ≤ bill w p + 1 := by
  unfold bill
  cases i with
  | some i =>
    rw [move_wheel,right_lane]
    have := abs_le.mp (Lane.lip p.right (some i))
    unfold price
    split_ifs <;> omega
  | none =>
    rw [gen,switch_wheel,mul_right,show button.right = 1 from rfl,mul_one]
    split_ifs with ex ey
    · simp only [price,rbit_A,cbit_A]
      split_ifs <;> omega
    · rw [ey,one_mul,Lane.path]
      simp only [price,cbit_B,rbit_B]
      split_ifs <;> omega
    rw [mul_one]; omega

lemma bill_bound (w : List C) (u) : bill w (val gen u) ≤ (u.length : ℤ) := by
  induction u using List.reverseRecOn with
  | nil => simp [bill,price,cbit,rbit,Lane.zero]
  | append_singleton u i ih =>
    rw [val_append,val_cons,val_nil,mul_one,List.length_append,List.length_singleton]
    have := bill_step w (val gen u) i
    omega

def press (z : Lane.Point C) : Village C := inl z * button * inl z⁻¹

@[simp] lemma press_right (z : Lane.Point C) : (press z).right = 1 := by simp [press,button]
lemma press_wheel (z : Lane.Point C) (x w) : wheel (press z) x w =
    if z = x then A else if z = x * Lane.code w then B else 1 := by
  have eq (p : Village C) (v : Lane.Point C) : wheel (p*inl v) x w = wheel p x w := by simp [wheel]
  rw [press,eq,switch_wheel]
  by_cases a : z = x <;> by_cases b : z = x * Lane.code w <;> simp [wheel,a,b]

def walk (w : List C) : List (Token C) := w.map fun a => some (true,a)
def visit (w : List C) := walk w ++ none :: back (walk w)
def coupon (w : List C) := none :: (visit w ++ [none])

omit [Lane C] in
@[simp] lemma walk_length (w : List C) : (walk w).length = w.length := by simp [walk]
omit [Lane C] in
@[simp] lemma visit_length (w : List C) : (visit w).length = 2*w.length+1 := by simp [visit]; omega
omit [Lane C] in
@[simp] lemma coupon_length (w : List C) : (coupon w).length = 2*w.length+3 := by simp [coupon]

omit [Lane C] in
lemma coupon_inj : Function.Injective (coupon (C := C)) := by
  intro u v e
  have l : u.length = v.length := by
    have q := congrArg List.length e
    simp only [coupon_length] at q
    omega
  have t : walk u = walk v := by
    have q := congrArg (fun w : List (Token C) => w.tail.take u.length) e
    simp only [coupon,visit,List.tail_cons,List.append_assoc] at q
    rw [List.take_append_of_le_length (by simp),List.take_append_of_le_length (by simp [l])] at q
    rw [List.take_of_length_le (by simp),List.take_of_length_le (by simp [l])] at q
    exact q
  have hi : Function.Injective (fun a : C => (some (true,a) : Token C)) :=
    fun _ _ h => (Prod.mk.inj (Option.some.inj h)).2
  exact (List.map_injective_iff.mpr hi) t

@[simp] lemma val_walk (w : List C) : val gen (walk w) = inl (Lane.code w) := by
  induction w with
  | nil => simp [walk,Lane.empty]
  | cons a w ih =>
    rw [Lane.cons]
    change gen (some (true,a)) * val gen (walk w) = inl (Lane.step (some (true,a)) * Lane.code w)
    rw [ih,map_mul]; rfl

@[simp] lemma val_visit (w : List C) : val gen (visit w) = press (Lane.code w) := by
  simp [visit,press,mul_assoc,gen]

@[simp] lemma val_coupon (w : List C) : val gen (coupon w) = button * press (Lane.code w) * button := by
  simp [coupon,gen,mul_assoc]

lemma key_ne {w : List C} (h : 0 < w.length) : Lane.code w ≠ 1 := by
  simpa using endpoint_ne h 1

lemma bill_coupon {w : List C} (h : 0 < w.length) :
    bill w (val gen (coupon w)) = 2*w.length + (3:ℤ) := by
  have e : wheel button 1 w = A := by simp [button,wheel,signal]
  rw [bill,val_coupon,wheel_mul,wheel_mul,press_wheel]
  simp only [mul_right,show button.right = 1 from rfl,press_right,inv_one,mul_one,one_mul,e,
    ite_eq_right (key_ne h),ite_true,Lane.zero]
  rw [price,ite_eq_right (by decide : ¬rbit (A*B*A) = 1),ite_eq_left (by decide : cbit (A*B*A) = 1)]
  ring

lemma coupon_minimal {R : Rules C} {w : List C} (h : 0 < w.length) (r : w ∉ R)
    {u : List (Token C)} (same : val (letter R) u = val (letter R) (coupon w)) :
    (coupon w).length ≤ u.length := by
  rw [letter_val,letter_val] at same
  have a : (val gen u).right = (val gen (coupon w)).right := by
    simpa only [clear_right] using congrArg right same
  have b := congrArg (fun p => wheel p 1 w) same
  simp only [clear_wheel,ite_eq_right r] at b
  have eq : bill w (val gen u) = bill w (val gen (coupon w)) := by rw [bill,bill,a,b]
  have z := bill_bound w u
  rw [eq,bill_coupon h] at z
  rw [coupon_length]
  omega

lemma press_commutes {R : Rules C} {w : List C} (h : 0 < w.length) (r : w ∈ R) :
    clear R button * clear R (press (Lane.code w)) = clear R (press (Lane.code w)) * clear R button := by
  rw [← map_mul,← map_mul]
  have a : (button : Village C).right = 1 := rfl
  refine lamp_ext (by simp [a]) (fun z => ?_) (fun x u => ?_)
  · simp only [clear_flag,flag_mul,a,press_right,inv_one,one_mul]; exact mul_comm _ _
  rw [clear_wheel,clear_wheel]
  split
  · rfl
  next hu =>
    have e : wheel button x u = if (1:(Lane.Point C)) = x then A else if 1 = x*Lane.code u then B else 1 := by
      simpa using switch_wheel (1:(Village C)) x u
    simp only [wheel_mul,a,press_right,inv_one,one_mul,e,press_wheel]
    by_cases p : (1:(Lane.Point C)) = x
    · subst x
      simp [key_ne h,show Lane.code w ≠ Lane.code u from fun q => hu (Lane.unique q ▸ r)]
    by_cases q : (1:(Lane.Point C)) = x*Lane.code u
    · have ne : Lane.code w ≠ x := by
        intro j
        rw [← j] at q
        have := congrArg Lane.height q
        simp only [Lane.zero,Lane.add,Lane.path] at this
        omega
      rw [ite_eq_right p,ite_eq_left q,ite_eq_right ne,← q,ite_eq_right (key_ne h),mul_one,one_mul]
    simp [p,q]

lemma cheaper {R : Rules C} {w : List C} (h : 0 < w.length) (r : w ∈ R) :
    val (letter R) (coupon w) = val (letter R) (visit w) := by
  rw [letter_val,letter_val,val_coupon,val_visit,map_mul,map_mul,press_commutes h r,
    mul_assoc,← map_mul,button_sq,map_one,mul_one]

end Cheeger.Speed.Street
