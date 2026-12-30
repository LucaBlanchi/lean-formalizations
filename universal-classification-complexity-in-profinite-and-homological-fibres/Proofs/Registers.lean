module

public import Proofs.RankFour
public import Mathlib.Computability.Primrec.List

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical

/-- The translation groups used in the simulation. -/
class Grid (A : Type) [AddCommGroup A] : Prop extends Countable A,
    Group.IsFinitelyPresented (Multiplicative A)

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

instance : Grid ℤ where

instance [Grid A] [Grid B] : Grid (A × B) where
  toIsFinitelyPresented := by
    have := fp_prod (G := Multiplicative A) (H := Multiplicative B)
    let e : (Multiplicative A × Multiplicative B) ≃* Multiplicative (A × B) :=
      ⟨⟨fun x => .ofAdd (x.1.toAdd,x.2.toAdd),fun y => (.ofAdd y.toAdd.1,.ofAdd y.toAdd.2),
        fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩
    exact Group.IsFinitelyPresented.equiv e

instance vecGrid (n : ℕ) : Grid (Fin n → ℤ) := by
  induction n with
  | zero => exact Grid.mk
  | succ n ih =>
    refine Grid.mk (toIsFinitelyPresented := ?_)
    let e : Multiplicative (ℤ × (Fin n → ℤ)) ≃* Multiplicative (Fin (n+1) → ℤ) :=
      ⟨⟨fun p => .ofAdd (Fin.cons p.toAdd.1 p.toAdd.2),
        fun q => .ofAdd (q.toAdd 0,Fin.tail q.toAdd),
        fun p => by simp,fun q => by simp⟩,?_⟩
    · exact Group.IsFinitelyPresented.equiv e
    · intro p q
      apply Multiplicative.toAdd.injective
      funext i
      cases i using Fin.cases <;> simp [Fin.cons]

/-- Every port is a translate of a subgroup embedding. -/
structure Port (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  lin : A →+ B
  off : B
  inj : Function.Injective lin

namespace Port

instance : CoeFun (Port A B) (fun _ => A → B) := ⟨fun f x => f.lin x + f.off⟩

lemma one_one (f : Port A B) : Function.Injective f :=
  fun _ _ h => f.inj (add_right_cancel h)

lemma add (f : Port A B) (x y : A) : f (x+y) = f.lin x + f y := by
  change f.lin _ + _ = _
  rw [map_add,add_assoc]

def pure (f : A →+ B) (h : Function.Injective f) : Port A B := ⟨f,0,h⟩
@[simp] lemma pure_app (f : A →+ B) (h : Function.Injective f) (x : A) :
    pure f h x = f x := add_zero _

def id (A : Type) [AddCommGroup A] : Port A A := pure (.id A) Function.injective_id
@[simp] lemma id_app (x : A) : id A x = x := add_zero _

def comp (g : Port B C) (f : Port A B) : Port A C :=
  ⟨g.lin.comp f.lin,g f.off,g.inj.comp f.inj⟩
@[simp] lemma comp_app (g : Port B C) (f : Port A B) (x : A) : g.comp f x = g (f x) :=
  (g.add (f.lin x) f.off).symm

def prod (f : Port A B) (g : Port C D) : Port (A × C) (B × D) :=
  ⟨f.lin.prodMap g.lin,(f.off,g.off),fun _ _ h =>
    Prod.ext (f.inj (congrArg Prod.fst h)) (g.inj (congrArg Prod.snd h))⟩
@[simp] lemma prod_app (f : Port A B) (g : Port C D) (x : A × C) :
    f.prod g x = (f x.1,g x.2) := rfl

def left (A B : Type) [AddCommGroup A] [AddCommGroup B] : Port A (A × B × ℤ) :=
  pure (.inl _ _) fun _ _ h => congrArg Prod.fst h
def right (A B : Type) [AddCommGroup A] [AddCommGroup B] : Port B (A × B × ℤ) :=
  ⟨(AddMonoidHom.inr _ _).comp (.inl _ _),(0,0,1),fun _ _ h => congrArg (fun x => x.2.1) h⟩
@[simp] lemma left_app (x : A) : left A B x = (x,0,0) := add_zero _
@[simp] lemma right_app (y : B) : right A B y = (0,y,1) :=
  Prod.ext (zero_add _) (Prod.ext (add_zero _) (zero_add _))

def twice : Port ℤ ℤ :=
  pure { toFun := fun n => 2*n, map_zero' := by simp, map_add' := fun x y => mul_add 2 x y } (fun _ _ h => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h)
@[simp] lemma twice_app (x : ℤ) : twice x = 2*x := add_zero _

def cons (c : B) : Port A (B × A) :=
  ⟨.inr _ _,(c,0),fun _ _ h => congrArg Prod.snd h⟩
@[simp] lemma cons_app (c : B) (x : A) : cons c x = (c,x) :=
  Prod.ext (zero_add _) (add_zero _)

end Port

class Tape (X : Type) where
  Raw : Type
  [add : AddCommGroup Raw]
  [grid : Grid Raw]
  pack : X → Raw
  inj : Function.Injective pack

attribute [instance_reducible] Tape.add
attribute [instance] Tape.add Tape.grid
open Tape

instance : Tape ℕ where
  Raw := ℤ
  pack n := 2^n
  inj := (pow_right_strictMono₀ (by decide : (1:ℤ) < 2)).injective

instance {A B : Type} [Tape A] [Tape B] : Tape (A × B) where
  Raw := Raw A × Raw B
  pack x := (pack x.1,pack x.2)
  inj _ _ h := Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))

instance (n : ℕ) : Tape (List.Vector ℕ n) where
  Raw := Fin n → ℤ
  pack v i := 2^(v.get i)
  inj := by
    intro x y he
    apply List.Vector.ext
    intro i
    exact (pow_right_strictMono₀ (by decide : (1:ℤ) < 2)).injective (congrFun he i)

end ProfiniteFibres.Machine
