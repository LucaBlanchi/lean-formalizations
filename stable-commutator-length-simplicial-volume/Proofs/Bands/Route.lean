module
public import Proofs.Bands.Matching

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} {B : Type u} [Group B]

structure Run (I : Type v) (A : Bool → Type u) where
  side : Bool
  start : I
  stop : I
  arrows : Word I (A side)
  chain : Walk start arrows stop
  pos : 1 ≤ degree arrows

abbrev Route (I : Type v) (A : Bool → Type u) := List (Run I A)
def Across (i : Bool) (x : I) : Route I A → Bool → I → Prop
  | [], j,y => i = j ∧ x = y
  | a::w,j,y => i = a.side ∧ x = a.start ∧ Across (!a.side) a.stop w j y

@[simp] lemma across_nil (i j : Bool) (x y : I) :
    Across i x ([] : Route I A) j y ↔ i = j ∧ x = y := Iff.rfl
@[simp] lemma across_cons (i j : Bool) (x y : I) (a : Run I A) (w : Route I A) :
    Across i x (a::w) j y ↔ i = a.side ∧ x = a.start ∧ Across (!a.side) a.stop w j y := Iff.rfl

lemma across_append (w t : Route I A) (i j : Bool) (x y : I) :
    Across i x (w++t) j y ↔ ∃ k z, Across i x w k z ∧ Across k z t j y := by
  induction w generalizing i x with
  | nil => simp
  | cons a w ih => simp only [cons_append,across_cons,ih,and_assoc,exists_and_left]

lemma Across.join {w t : Route I A} {i k j : Bool} {x z y : I}
    (h : Across i x w k z) (e : Across k z t j y) :
    Across i x (w++t) j y := (across_append _ _ _ _ _ _).mpr ⟨_,_,h,e⟩

def takeSide (i : Bool) (a : Run I A) : Word I (A i) :=
  if h : a.side = i then h ▸ a.arrows else []
def stock (i : Bool) (w : Route I A) := w.flatMap (takeSide i)
def tips (i : Bool) (w : Route I A) := w.flatMap fun a => if a.side = i then [a.stop] else []

@[simp] lemma stock_nil (i : Bool) : stock i ([] : Route I A) = [] := rfl
@[simp] lemma stock_cons (i : Bool) (a : Run I A) (w : Route I A) :
    stock i (a::w) = takeSide i a ++ stock i w := rfl
@[simp] lemma stock_append (i : Bool) (w t : Route I A) :
    stock i (w++t) = stock i w ++ stock i t := by simp [stock]
@[simp] lemma tips_nil (i : Bool) : tips i ([] : Route I A) = [] := rfl
@[simp] lemma tips_cons (i : Bool) (a : Run I A) (w : Route I A) :
    tips i (a::w) = if a.side = i then a.stop :: tips i w else tips i w := by
  simp [tips];split <;> simp
@[simp] lemma tips_append (i : Bool) (w t : Route I A) :
    tips i (w++t) = tips i w ++ tips i t := by simp [tips]

variable [∀ i, Group (A i)] (φ : ∀ i, B →* A i)
def place (a : Run I A) : PushoutI φ := PushoutI.of a.side (wt a.arrows)
def value (w : Route I A) := (w.map (place φ)).prod
def ready (a : Run I A) := wt a.arrows ∈ (φ a.side).range → 2 ≤ degree a.arrows
def standard (w : Route I A) := ∀ a ∈ w, ready φ a

@[simp] lemma value_nil : value φ ([] : Route I A) = 1 := rfl
@[simp] lemma value_cons (a : Run I A) (w : Route I A) :
    value φ (a::w) = place φ a * value φ w := rfl
@[simp] lemma value_append (w t : Route I A) :
    value φ (w++t) = value φ w * value φ t := by simp [value]

end DiagonalAmalgam.Bands
