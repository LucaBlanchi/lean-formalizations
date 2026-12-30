module

public import Proofs.Iterate

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
open Tape
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y Z : Type} [Tape X] [Tape Y] [Tape Z]

lemma rewire (f : X → Y) (g : Y → X) (h : ∀ y, f (g y) = y)
    (a : Raw X →+ Raw Y) (hi : Function.Injective a)
    (he : ∀ x, a (pack x) = pack (f x)) : Runs f := by
  apply chart (Port.pure a hi)
  · intro x
    rw [Port.pure_app,he]
  · intro v y e
    rw [Port.pure_app] at e
    exact ⟨g y,hi (by rw [he,h,e])⟩

lemma ident (X : Type) [Tape X] : Runs (fun x : X => x) :=
  rewire _ id (fun _ => rfl) (.id _) Function.injective_id (fun _ => rfl)

lemma swap (X Y : Type) [Tape X] [Tape Y] :
    Runs (fun x : X × Y => (x.2,x.1)) := by
  let a : Raw (X × Y) →+ Raw (Y × X) := {
    toFun := fun x => (x.2,x.1)
    map_zero' := rfl
    map_add' _ _ := rfl }
  exact rewire _ Prod.swap (fun _ => rfl) a
    (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun _ => rfl)

lemma assoc (X Y Z : Type) [Tape X] [Tape Y] [Tape Z] :
    Runs (fun x : (X × Y) × Z => (x.1.1,x.1.2,x.2)) := by
  let a : Raw ((X × Y) × Z) →+ Raw (X × Y × Z) := {
    toFun := fun x => (x.1.1,x.1.2,x.2)
    map_zero' := rfl
    map_add' _ _ := rfl }
  let b (y : Raw (X × Y × Z)) : Raw ((X × Y) × Z) := ((y.1,y.2.1),y.2.2)
  exact rewire _ (fun y => ((y.1,y.2.1),y.2.2)) (fun _ => rfl) a
    (fun _ _ h => congrArg b h) (fun _ => rfl)

lemma diag (X : Type) [Tape X] : Runs (fun x : X => (x,x)) := by
  let a : Raw X →+ Raw (X × X) := (AddMonoidHom.id _).prod (AddMonoidHom.id _)
  have hi : Function.Injective a := fun _ _ h => congrArg Prod.fst h
  apply chart (Port.pure a hi)
  · intro x
    rw [Port.pure_app]
    rfl
  · intro v y h
    rw [Port.pure_app] at h
    exact ⟨y.1,congrArg Prod.fst h.symm⟩

lemma Runs.join {f : X → Y} {g : X → Z} (hf : Runs f) (hg : Runs g) :
    Runs (fun x => (f x,g x)) :=
  (hg.carry Y).comp ((swap X Y).comp ((hf.carry X).comp (diag X)))

lemma Runs.keep {f : X → Y} (hf : Runs f) (Z : Type) [Tape Z] :
    Runs (fun x : X × Z => (f x.1,x.2)) :=
  (swap Z Y).comp ((hf.carry Z).comp (swap X Z))

lemma eraseNat (X : Type) [Tape X] : Runs (fun p : ℕ × X => p.2) :=
  (ident X).loop.of_eq (fun x => by change id^[x.1] x.2 = _; simp)

lemma succ : Runs Nat.succ := by
  apply chart Port.twice
  · intro x
    exact (Port.twice_app _).trans (pow_succ' (2:ℤ) x).symm
  · intro v y e
    rw [Port.twice_app] at e
    obtain ⟨n,_,h⟩ := (half v y).mp e.symm
    exact ⟨n,h⟩

lemma fix (X : Type) [Tape X] (y : Y) : Runs (fun x : X => (y,x)) := by
  apply chart (Port.cons (pack y))
  · intro x
    rw [Port.cons_app]
    rfl
  · intro v z h
    rw [Port.cons_app] at h
    exact ⟨z.2,congrArg Prod.snd h.symm⟩

end ProfiniteFibres.Machine
