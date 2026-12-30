module

public import Proofs.Plumbing

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
open Tape
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y Z : Type} [Tape X] [Tape Y] [Tape Z]
open List.Vector
abbrev V (n : ℕ) := List.Vector ℕ n
variable {n m : ℕ}

lemma vect (n : ℕ) : Runs (fun x : ℕ × V n => x.1 ::ᵥ x.2) := by
  let a : Raw (ℕ × V n) →+ Raw (V (n+1)) := {
    toFun := fun x => Fin.cons x.1 x.2
    map_zero' := by
      funext i
      cases i using Fin.cases <;> simp <;> rfl
    map_add' x y := by
      funext i
      cases i using Fin.cases <;> simp <;> rfl }
  apply rewire _ (fun v => (v.head,v.tail)) cons_head_tail a
  · exact (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).injective
  · intro p
    funext i
    change Fin.cons (α := fun _ : Fin (n+1) => ℤ) ((2 : ℤ)^p.1) (fun j => 2^(p.2.get j)) i = 2^((p.1 ::ᵥ p.2).get i)
    cases i using Fin.cases <;> simp

lemma splitV (n : ℕ) : Runs (fun x : V (n+1) => (x.head,x.tail)) := by
  let a : Raw (V (n+1)) →+ Raw (ℕ × V n) := {
    toFun := fun x => (x 0,Fin.tail x)
    map_zero' := rfl
    map_add' _ _ := rfl }
  apply rewire _ (fun x => x.1 ::ᵥ x.2) (fun _ => by simp) a
  · exact (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).symm.injective
  · intro v
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact congrArg (fun n => (2 : ℤ)^n) (get_zero v)
    · exact congrArg (fun n => (2 : ℤ)^n) (get_tail_succ v i).symm

lemma eraseNil (X : Type) [Tape X] : Runs (fun p : V 0 × X => p.2) := by
  let a : Raw (V 0 × X) →+ Raw X := AddMonoidHom.snd _ _
  apply rewire _ (fun x => (nil,x)) (fun _ => rfl) a
  · intro x y he
    exact Prod.ext (Subsingleton.elim (α := Fin 0 → ℤ) _ _) he
  · exact fun _ => rfl

lemma eraseVec (n : ℕ) (X : Type) [Tape X] : Runs (fun p : V n × X => p.2) := by
  induction n with
  | zero => exact eraseNil X
  | succ n ih =>
    exact ih.comp ((eraseNat _).comp ((assoc _ _ _).comp ((splitV n).keep X)))

lemma runs_const (y : Y) : Runs (fun _ : V n => y) :=
  (eraseVec n Y).comp ((swap Y (V n)).comp (fix (V n) y))

lemma runs_head (n : ℕ) : Runs (fun v : V (n+1) => v.head) :=
  (eraseVec n ℕ).comp ((swap ℕ (V n)).comp (splitV n))

lemma runs_tail (n : ℕ) : Runs (fun v : V (n+1) => v.tail) :=
  (eraseNat (V n)).comp (splitV n)

lemma runs_get (i : Fin n) : Runs (fun v : V n => v.get i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact (runs_head n).of_eq (fun v => (get_zero v).symm)
    | succ i => exact ((ih i).comp (runs_tail n)).of_eq (fun v => get_tail_succ v i)

lemma runs_vec (g : V m → V n) (h : ∀ i, Runs (fun x => (g x).get i)) : Runs g := by
  induction n with
  | zero => exact (runs_const (n := m) (nil : V 0)).of_eq (fun _ => Subsingleton.elim _ _)
  | succ n ih =>
    have hh := (h 0).of_eq (g := fun x => (g x).head) (fun x => get_zero _)
    have ht := ih (fun x => (g x).tail)
      (fun i => (h i.succ).of_eq fun x => (get_tail_succ _ _).symm)
    exact ((vect n).comp (hh.join ht)).of_eq (fun x => cons_head_tail _)

end ProfiniteFibres.Machine
