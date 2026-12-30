module

public import Proofs.VectorRun

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
open Tape
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {X Y Z : Type} [Tape X] [Tape Y] [Tape Z]

open List.Vector
variable {n m : ℕ}

lemma Runs.cons {f : X → ℕ} {g : X → V n} (hf : Runs f) (hg : Runs g) :
    Runs (fun x => f x ::ᵥ g x) := (vect n).comp (hf.join hg)

lemma iter (g : V (n+2) → ℕ) (hg : Runs g) :
    Runs (fun v : ℕ × V (n+2) =>
      (fun x : V (n+2) => x.head.succ ::ᵥ g x ::ᵥ x.tail.tail)^[v.1] v.2) :=
  ((succ.comp (runs_head _)).cons (hg.cons ((runs_tail _).comp (runs_tail _)))).loop

lemma recursor {f : V n → ℕ} {g : V (n+2) → ℕ} (hf : Runs f) (hg : Runs g) :
    Runs (fun v : V (n+1) => (v.head.rec (f v.tail) fun y z => g (y ::ᵥ z ::ᵥ v.tail) : ℕ)) := by
  let step (x : V (n+2)) := x.head.succ ::ᵥ g x ::ᵥ x.tail.tail
  have he (v : V n) (k : ℕ) : step^[k] (0 ::ᵥ f v ::ᵥ v) =
      k ::ᵥ (k.rec (f v) fun y z => g (y ::ᵥ z ::ᵥ v)) ::ᵥ v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      simp [step]
  let r := (runs_head n).join (((runs_const (0:ℕ)).cons (hf.cons (ident _))).comp (runs_tail n))
  apply (((runs_head n).comp (runs_tail _)).comp ((iter g hg).comp r)).of_eq
  intro v
  change (step^[v.head] (0 ::ᵥ f v.tail ::ᵥ v.tail)).tail.head = _
  rw [he,tail_cons,head_cons]

theorem compile {f : V n → ℕ} (h : Primrec f) : Runs f := by
  have h' := Nat.Primrec'.of_prim h
  clear h
  induction h' with
  | zero => exact runs_const 0
  | succ => exact succ.comp (runs_head 0)
  | get i => exact runs_get i
  | comp g _ _ hf hg =>
    apply hf.comp
    exact runs_vec _ (fun i => (hg i).of_eq (fun v => by simp))
  | prec _ _ hf hg => exact recursor hf hg

abbrev Args := ℕ × ℕ × ℕ

lemma vectorize : Runs (fun x : Args => x.1 ::ᵥ x.2.1 ::ᵥ x.2.2 ::ᵥ nil) := by
  have hnil : Runs (fun x : ℕ => x ::ᵥ nil) :=
    (vect _).comp ((swap _ _).comp (fix ℕ (nil : V 0)))
  exact (vect 2).comp (((vect 1).comp (hnil.carry ℕ)).carry ℕ)

theorem triple {f : Args → ℕ} (h : Primrec f) : Runs f := by
  let F (v : V 3) := f (v.head,v.tail.head,v.tail.tail.head)
  have he : Primrec F := h.comp (Primrec.vector_head.pair
    ((Primrec.vector_head.comp .vector_tail).pair
      (Primrec.vector_head.comp (Primrec.vector_tail.comp .vector_tail))))
  exact ((compile he).comp vectorize).of_eq fun _ => by simp [F]

end ProfiniteFibres.Machine
