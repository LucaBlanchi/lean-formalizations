module

public import Proofs.Dial

@[expose] public noncomputable section

namespace Cheeger.Speed.Street
open Classical

abbrev Token (C : Type) := Option (Bool × C)
abbrev Rules (C : Type) := Set (List C)
def turn {C : Type} : Token C → Token C
  | none => none
  | some (b,a) => some (!b,a)

/-- A family of positive generators with a height homomorphism
and distinct positive products. Both the metabelian base and
the free tree below use the same dihedral switches. -/
class Lane (C : Type) where
  Point : Type
  [group : Group Point]
  step : Token C → Point
  one : step none = 1
  inj : Function.Injective step
  rev : ∀ i, step (turn i) = (step i)⁻¹
  code : List C → Point
  empty : code [] = 1
  cons : ∀ a w, code (a::w) = step (some (true,a)) * code w
  unique : Function.Injective code
  height : Point → ℤ
  zero : height 1 = 0
  add : ∀ x y, height (x*y) = height x + height y
  path : ∀ w, height (code w) = w.length
  lip : ∀ x i, |height (x*step i) - height x| ≤ 1

attribute [instance_reducible,instance] Lane.group

instance solvableLane : Lane Color where
  Point := P
  step := move
  one := rfl
  inj := move_inj
  rev := by rintro (_|⟨(_|_),a⟩) <;> simp [turn,move]
  code := key
  empty := rfl
  cons := fun _ _ => rfl
  unique := key_inj
  height := ht
  zero := rfl
  add := ht_mul
  path := ht_key
  lip := ht_step

end Cheeger.Speed.Street
