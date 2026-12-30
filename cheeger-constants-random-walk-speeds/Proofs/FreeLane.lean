module

public import Proofs.Interval
public import Mathlib.GroupTheory.FreeGroup.Reduce

@[expose] public noncomputable section

namespace Cheeger.Speed.Mini
open Classical Finset Street Multiplicative

abbrev Color := Fin 6
abbrev X := FreeGroup Color
abbrev Letter := Token Color
abbrev Policy := Rules Color
abbrev Edge := Bool × Color
abbrev Tag := Color × Bool

def unit (i : Edge) : X := FreeGroup.mk [(i.2,i.1)]
def step : Letter → X
  | none => 1
  | some i => unit i

def rise : X →* Multiplicative ℤ := FreeGroup.lift fun _ => ofAdd 1
def height (x : X) := toAdd (rise x)
def key (w : List Color) : X := val (fun a => unit (true,a)) w
def line (w : List Color) : List Tag := w.map fun a => (a,true)

@[simp] lemma unit_word (i) : (unit i).toWord = [(i.2,i.1)] := by
  simp [unit]
lemma inverse (i : Edge) : unit (!i.1,i.2) = (unit i)⁻¹ := by rcases i with ⟨(_|_),a⟩ <;> rfl
@[simp] lemma rise_unit (b : Bool) (a : Color) :
    height (unit (b,a)) = if b then 1 else -1 := by
  cases b <;> simp [height,unit,rise,FreeGroup.lift_mk]

lemma step_inj : Function.Injective step := by
  intro i j e
  have eq := congrArg FreeGroup.toWord e
  cases i <;> cases j <;> simp [step,Prod.ext_iff] at eq ⊢
  tauto

lemma word_key (w : List Color) : (key w).toWord = line w := by
  induction w with
  | nil => simp [key,line]
  | cons a w ih =>
    change (FreeGroup.mk [(a,true)] * key w).toWord = (a,true)::line w
    rw [FreeGroup.toWord_mk_mul_eq,ih]
    cases w <;> simp [line]

lemma key_inj : Function.Injective key := by
  intro u v e
  have h := congrArg FreeGroup.toWord e
  simp only [word_key,line] at h
  exact List.map_injective_iff.mpr (show Function.Injective (fun a : Color => (a,true)) from fun _ _ h => (Prod.mk.inj h).1) h

lemma height_key (w : List Color) : height (key w) = w.length := by
  induction w with
  | nil => simp [key,height]
  | cons a w ih =>
    change height (unit (true,a) * key w) = _
    have add (x y) : height (x*y) = height x + height y := by simp [height]
    simp [add,ih,add_comm]

instance freeLane : Lane Color where
  Point := X
  step := step
  one := rfl
  inj := step_inj
  rev := by rintro (_|⟨b,a⟩); simp [step,turn]; exact inverse (b,a)
  code := key
  empty := rfl
  cons := fun _ _ => rfl
  unique := key_inj
  height := height
  zero := by simp [height]
  add := by simp [height]
  path := height_key
  lip := by
    have add (x y) : height (x*y) = height x + height y := by simp [height]
    rintro x (_|⟨(_|_),a⟩) <;> simp [step,add]

abbrev Lamp := Village Color
lemma edge_inj : Function.Injective unit := fun i j e => Option.some.inj (step_inj (show step (some i) = step (some j) from e))
lemma edge_word (p : X) (i : Edge) :
    (p*unit i).toWord =
      if p.toWord.getLast? = some (i.2,!i.1) then p.toWord.dropLast else p.toWord ++ [(i.2,i.1)] := by
  simp only [unit,FreeGroup.toWord_mul_mk_eq,List.concat_eq_append]

end Cheeger.Speed.Mini
