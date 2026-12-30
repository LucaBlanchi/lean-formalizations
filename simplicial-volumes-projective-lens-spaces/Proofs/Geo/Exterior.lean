module

public import Proofs.Geo.Leibniz

/-! Insertion squares to zero and commutes with the even shuffle operator. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G : Type} (a b c : G) (f : Test G)

lemma anticommute (w : Word G) : ins a (ins b f) w + ins b (ins a f) w = 0 := by
  induction w generalizing f with
  | nil => simp [ins,pre]
  | cons x w ih =>
    rw [ins,ins,ins,pre_ins b x f,ins_sub,Pi.sub_apply,ins.eq_2 b (ins a f),ins,ins,
      pre_ins a x f,ins_sub,Pi.sub_apply]
    have h := ih (pre x f)
    simp only [pre] at h ⊢
    omega

lemma ins_square : ins a (ins a f) = 0 := by
  funext w
  have t := anticommute a a f w
  rw [Pi.zero_apply]
  omega

lemma commute : duo a b (ins c f) = ins c (duo a b f) := by
  funext w
  induction w generalizing f with
  | nil => simp [duo,ins,pre];ring
  | cons x w ih =>
    rw [duo,pre_ins c a,ins_sub,Pi.sub_apply,pre_ins c x,duo_sub,Pi.sub_apply,ih,
      ins.eq_2 c (duo a b f),duo,duo,pre_duo,ins_add,Pi.add_apply]
    have h := anticommute b c (pre a f) (x::w)
    rw [ins.eq_2 c] at h
    omega

end CyclicBar.Geo
