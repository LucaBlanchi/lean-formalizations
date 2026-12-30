module

public import Proofs.Lane

@[expose] public noncomputable section

namespace Cheeger.Speed.Street
open Classical RegularWreathProduct

abbrev Panel (C : Type) := Bit × (List C → Dial)
abbrev Village (C : Type) [Lane C] := Panel C ≀ᵣ Lane.Point C

abbrev Switch := Panel Color
abbrev Lamp := Village Color
abbrev Policy := Rules Color

variable {C : Type} [Lane C]

def signal (z : Lane.Point C) (w : List C) : Dial :=
  if z = 1 then A else if z * Lane.code w = 1 then B else 1

def button : Village C := ⟨fun z => (if z = 1 then on else 1, signal z),1⟩

def gen : Token C → (Village C)
  | none => button
  | some i => inl (Lane.step (some i))

def clear (R : Rules C) : Village C →* (Village C) where
  toFun p := ⟨fun z => ((p.left z).1,fun w => if w ∈ R then 1 else (p.left z).2 w),p.right⟩
  map_one' := by
    refine RegularWreathProduct.ext ?_ rfl
    funext z; refine Prod.ext rfl ?_
    funext w; simp
  map_mul' p q := by
    refine RegularWreathProduct.ext ?_ rfl
    funext z; refine Prod.ext rfl ?_
    funext w; simp; split <;> simp

def letter (R : Rules C) := clear R ∘ gen
def flag (p : Village C) (z : Lane.Point C) := (p.left z).1
def wheel (p : Village C) (z : Lane.Point C) (w : List C) := (p.left z).2 w

lemma lamp_ext {p q : Village C} (e : p.right = q.right)
    (b : ∀ z, flag p z = flag q z) (d : ∀ z w, wheel p z w = wheel q z w) : p = q := by
  refine RegularWreathProduct.ext ?_ e
  funext z
  exact Prod.ext (b z) (funext (d z))

@[simp] lemma flag_one (z : Lane.Point C) : flag 1 z = 1 := rfl
@[simp] lemma wheel_one (z : Lane.Point C) (w) : wheel 1 z w = 1 := rfl
lemma flag_mul (p q : Village C) (z) : flag (p*q) z = flag p z * flag q (p.right⁻¹*z) := rfl
lemma wheel_mul (p q : Village C) (z w) : wheel (p*q) z w = wheel p z w * wheel q (p.right⁻¹*z) w := rfl

@[simp] lemma clear_right (R : Rules C) (p) : (clear R p).right = p.right := rfl
@[simp] lemma clear_flag (R : Rules C) (p z) : flag (clear R p) z = flag p z := rfl
lemma clear_wheel (R : Rules C) (p z w) : wheel (clear R p) z w = if w ∈ R then 1 else wheel p z w := rfl

lemma clear_clear {R T : Rules C} (incl : R ⊆ T) (p) : clear T (clear R p) = clear T p := by
  refine lamp_ext rfl (fun _ => rfl) ?_
  intro z w
  rw [clear_wheel,clear_wheel,clear_wheel]
  split
  · rfl
  next h => rw [ite_eq_right (mt (fun hr => incl hr) h)]

@[simp] lemma gen_right (i : Token C) : (gen i).right = Lane.step i := by
  cases i
  · exact Lane.one.symm
  rfl
@[simp] lemma letter_right (R : Rules C) (i) : (letter R i).right = Lane.step i := gen_right i

lemma button_sq : (button : Village C) * button = 1 := by
  refine lamp_ext (by simp [button]) (fun z => ?_) (fun z w => ?_)
  · simp [button,flag]; split <;> simp
  simp [button,wheel,signal]; split_ifs <;> simp

@[simp] lemma gen_flip (a : Token C) : gen (turn a) = (gen a)⁻¹ := by
  cases a with
  | none => exact eq_inv_of_mul_eq_one_left button_sq
  | some i =>
    change inl (Lane.step (turn (some i))) = (inl (Lane.step (some i)) : Village C)⁻¹
    rw [Lane.rev,map_inv]

@[simp] lemma letter_flip (R : Rules C) (a) : letter R (turn a) = (letter R a)⁻¹ := by
  simp [letter]

lemma letter_inj (R : Rules C) : Function.Injective (letter R) := by
  intro i j e
  apply Lane.inj
  simpa using congrArg right e

lemma letter_ne (R : Rules C) (i) : letter R i ≠ 1 := by
  intro e
  have t := congrArg right e
  rw [letter_right,one_right] at t
  obtain rfl : i = none := Lane.inj (t.trans Lane.one.symm)
  apply on_ne
  simpa [letter,gen,button,flag,clear] using congrArg (fun p => flag p 1) e

lemma letter_val (R : Rules C) (u) : val (letter R) u = clear R (val gen u) := by
  induction u with
  | nil => simp
  | cons i u ih => rw [val_cons,val_cons,map_mul,ih]; rfl

lemma letter_map {R T : Rules C} (incl : R ⊆ T) (u) : clear T (val (letter R) u) = val (letter T) u := by
  rw [letter_val,letter_val,clear_clear incl]

@[simp] lemma val_right (u : List (Token C)) : (val gen u).right = val Lane.step u := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [ih]

def back (u : List (Token C)) := u.reverse.map turn

omit [Lane C] in
@[simp] lemma back_length (u : List (Token C)) : (back u).length = u.length := by simp [back]
@[simp] lemma gen_back (u : List (Token C)) : val gen (back u) = (val gen u)⁻¹ := by
  induction u with
  | nil => simp [back]
  | cons i u ih =>
    rw [show back (i::u) = back u ++ [turn i] by simp [back]]
    simp [ih]

lemma right_lane (p : Village C) (a) : (p*gen a).right = p.right * Lane.step a := by simp
lemma switch_flag (p : Village C) (z) : flag (p*button) z =
    flag p z * (if p.right = z then on else 1) := by
  simp [button,flag,inv_mul_eq_one]

lemma switch_wheel (p : Village C) (z w) : wheel (p*button) z w =
    wheel p z w * (if p.right = z then A else if p.right = z * Lane.code w then B else 1) := by
  simp [button,wheel,signal,mul_assoc,inv_mul_eq_one]

@[simp] lemma move_flag (p : Village C) (i z) : flag (p * gen (some i)) z = flag p z := by
  simp [gen,flag]
@[simp] lemma move_wheel (p : Village C) (i z w) : wheel (p * gen (some i)) z w = wheel p z w := by
  simp [gen,wheel]

end Cheeger.Speed.Street
