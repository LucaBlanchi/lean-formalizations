module

public import Proofs.Geo.Batch

/-! Shuffling an entire weighted family of two-letter blocks. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G L K : Type}

lemma Batch.exchange (B : Batch G) (C : Batch L) (f : G → L → ℤ) :
    B.apply (fun x => C.apply (f x)) = C.apply (fun y => B.apply (fun x => f x y)) := by
  simp only [Batch.apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma ins_batch (a : G) (B : Batch L) (f : L → Test G) (w : Word G) :
    ins a (fun z => B.apply (fun y => f y z)) w = B.apply (fun y => ins a (f y) w) := by
  induction w generalizing f with
  | nil => rfl
  | cons x w ih =>
    rw [ins]
    have t := ih (fun y => pre x (f y))
    change _ - ins a (fun z => B.apply (fun y => pre x (f y) z)) w = _
    rw [t,←Batch.sub]
    rfl

lemma duo_batch (a b : G) (B : Batch L) (f : L → Test G) (w : Word G) :
    duo a b (fun z => B.apply (fun y => f y z)) w = B.apply (fun y => duo a b (f y) w) := by
  induction w generalizing f with
  | nil => rfl
  | cons x w ih =>
    rw [duo]
    change ins b (fun z => B.apply (fun y => pre a (f y) z)) (x::w) +
      duo a b (fun z => B.apply (fun y => pre x (f y) z)) w = _
    rw [ins_batch,ih,←Batch.linear]
    rfl

lemma signed_batch [AddCommGroup G] (B : Batch L) (f : L → Test G) (w : Word G) :
    signed (fun z => B.apply (fun y => f y z)) w = B.apply (fun y => signed (f y) w) := by
  have t (w : Word G) (f : L → Test G) :
      signedRest (fun z => B.apply (fun y => f y z)) w = B.apply (fun y => signedRest (f y) w) := by
    induction w generalizing f with
    | nil => simp [signedRest,Batch.apply]
    | cons x w ih =>
      cases w with
      | nil => rfl
      | cons a w =>
        rw [signedRest]
        have q := ih (fun y => pre x (f y))
        change _ - signedRest (fun z => B.apply (fun y => pre x (f y) z)) (a::w) = _
        rw [q,←Batch.sub]
        rfl
  cases w with
  | nil => simp [signed,Batch.apply]
  | cons a w =>
    simp only [signed,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.tail_cons,t]
    exact (B.sub _ _).symm

variable (B : Batch (G × G))

def lead (f : Test G) : Test G := fun w => B.apply fun y => ins y.2 (pre y.1 f) w

def shuffle (f : Test G) : Test G := fun w => B.apply fun y => duo y.1 y.2 f w

lemma shuffle_ins (a : G) (f : Test G) : shuffle B (ins a f) = ins a (shuffle B f) := by
  funext w
  unfold shuffle
  rw [ins_batch]
  simp only [commute]

lemma pre_shuffle (a : G) (f : Test G) :
    pre a (shuffle B f) = pre a (lead B f) + shuffle B (pre a f) := by
  funext w
  simp only [pre,shuffle,lead,duo,Pi.add_apply,Batch.apply,mul_add,sum_add_distrib]

lemma lead_shuffle (f : Test G) :
    lead B (shuffle B f) = lead B (lead B f) + shuffle B (lead B f) := by
  funext w
  have t : lead B (shuffle B f) w = lead B (lead B f) w +
      B.apply (fun y => shuffle B (ins y.2 (pre y.1 f)) w) := by
    simp only [lead,pre_shuffle,ins_add,Pi.add_apply,shuffle_ins,Batch.apply,mul_add,sum_add_distrib]
  rw [t,Pi.add_apply]
  congr 1
  unfold shuffle lead
  simp only [duo_batch]
  exact B.exchange B _

def Boundary (g : G) [AddCommGroup G] (m : ℤ) :=
  ∀ f : G → ℤ, B.apply (fun y => f y.1 + f y.2 - f (y.1+y.2)) = m*f g

lemma shuffle_signed [AddCommGroup G] {g : G} {m : ℤ} (h : Boundary B g m) (f : Test G) :
    shuffle B (signed f) = signed (shuffle B f) + (fun w => m * ins g f w) := by
  funext w
  unfold shuffle
  rw [Pi.add_apply,signed_batch,←h (fun a => ins a f w),←Batch.linear]
  simp only [duo_signed];rfl

end CyclicBar.Geo
