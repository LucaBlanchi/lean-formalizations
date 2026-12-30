module

public import Proofs.Registers

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
open Tape
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y Z : Type} [Tape X] [Tape Y] [Tape Z]

/-- A wire connects two translates of the same lattice. -/
structure Wire (A : Type) [AddCommGroup A] where
  R : Type
  [add : AddCommGroup R]
  [grid : Grid R]
  l : Port R A
  r : Port R A

attribute [instance] Wire.add Wire.grid

namespace Wire
def map (w : Wire A) (f : Port A B) : Wire B := ⟨w.R,f.comp w.l,f.comp w.r⟩

def carry (w : Wire A) (B : Type) [AddCommGroup B] [Grid B] : Wire (B × A) :=
  ⟨B × w.R,(Port.id B).prod w.l,(Port.id B).prod w.r⟩

def Holds (w : Wire A) (P : A → Prop) := ∀ x, P (w.l x) ↔ P (w.r x)

@[simp] lemma map_holds (w : Wire A) (f : Port A B) (P : B → Prop) :
    (w.map f).Holds P ↔ w.Holds (fun v => P (f v)) := by
  change (∀ x, P ((f.comp w.l) x) ↔ P ((f.comp w.r) x)) ↔ _
  simp only [Port.comp_app,Holds]

lemma carry_holds [Grid B] (w : Wire A) (P : B × A → Prop) :
    (w.carry B).Holds P ↔ ∀ b, w.Holds (fun v => P (b,v)) := by
  change (∀ x : B × w.R, P (((Port.id B).prod w.l) x) ↔ P (((Port.id B).prod w.r) x)) ↔ _
  simp only [Prod.forall,Port.prod_app,Port.id_app,Holds]

end Wire

def mark (p : X → Prop) (a : Raw X) := ∃ x, pack x = a ∧ p x

@[simp] lemma mark_pack (p : X → Prop) (x : X) : mark p (pack x) ↔ p x :=
  ⟨by rintro ⟨y,h,hy⟩; rwa [← inj h],fun h => ⟨x,rfl,h⟩⟩

lemma mark_prod (p : X × Y → Prop) (a : Raw X) (b : Raw Y) :
    mark p (a,b) ↔ ∃ x, pack x = a ∧ mark (fun y => p (x,y)) b := by
  constructor
  · rintro ⟨⟨x,y⟩,h,hp⟩
    exact ⟨x,congrArg Prod.fst h,y,congrArg Prod.snd h,hp⟩
  rintro ⟨x,hx,y,hy,h⟩
  exact ⟨(x,y),Prod.ext hx hy,h⟩

/-- A finite diagram equipped with two interfaces. -/
structure Diagram (X Y : Type) [Tape X] [Tape Y] where
  B : Type
  [add : AddCommGroup B]
  [grid : Grid B]
  ι : Type
  [fin : Finite ι]
  w : ι → Wire B
  start : Port (Raw X) B
  stop : Port (Raw Y) B

attribute [instance] Diagram.add Diagram.grid Diagram.fin

namespace Diagram
variable (d : Diagram X Y)

def Inv (P : d.B → Prop) := ∀ i, (d.w i).Holds P
def Paths (f : X → Y) := ∀ (P : d.B → Prop), d.Inv P → ∀ x,
  P (d.start (pack x)) ↔ P (d.stop (pack (f x)))
def Exact (f : X → Y) := ∀ (p : Y → Prop), ∃ P, d.Inv P ∧
  (∀ a, P (d.start a) ↔ mark (fun x => p (f x)) a) ∧ (∀ b, P (d.stop b) ↔ mark p b)

end Diagram

/-- Each computation gives paths. Each predicate on the outputs lifts to
an invariant with exactly the specified restrictions on the two ports.
The latter condition rules out any unintended paths through invalid codes. -/
def Runs (f : X → Y) := ∃ d : Diagram X Y, d.Paths f ∧ d.Exact f

lemma Runs.of_eq {f g : X → Y} (h : Runs f) (e : ∀ x, f x = g x) : Runs g :=
  funext e ▸ h

lemma chart (a : Port (Raw X) (Raw Y)) (f : X → Y) (h : ∀ x, a (pack x) = pack (f x))
    (back : ∀ v y, a v = pack y → ∃ x : X, pack x = v) : Runs f := by
  let d : Diagram X Y := ⟨Raw Y,Empty,Empty.elim,a,Port.id _⟩
  refine ⟨d,fun P _ x => ?_,fun p => ⟨mark p,fun i => i.elim,?_,?_⟩⟩
  · change P (a (pack x)) ↔ P (Port.id _ _)
    rw [h,Port.id_app]
  · intro v
    change mark p (a v) ↔ _
    constructor
    · rintro ⟨y,hy,hp⟩
      obtain ⟨x,rfl⟩ := back _ _ hy.symm
      rw [h] at hy
      exact ⟨x,rfl,by change p (f x); rwa [← inj hy]⟩
    · rintro ⟨x,rfl,hp⟩
      exact ⟨f x,(h x).symm,hp⟩
  · intro b
    change mark p (Port.id _ b) ↔ _
    rw [Port.id_app]

end ProfiniteFibres.Machine
