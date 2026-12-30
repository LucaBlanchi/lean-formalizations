module

public import Proofs.Geo.Insert

/-! The shuffle boundary rule for a one- or two-letter factor. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G : Type} [AddCommGroup G]

lemma rest_cons (f : Test G) (x : G) (w : Word G) :
    signedRest f (x::w) = merge x f w - signedRest (pre x f) w :=
  congrFun (pre_rest x f) w

lemma ins_rest (a : G) (f : Test G) (w : Word G) :
    ins a (signedRest f) w + signedRest (ins a f) w = f w := by
  induction w generalizing f with
  | nil => simp [ins,signedRest]
  | cons x w ih =>
    rw [ins,signedRest,pre_rest,ins_sub,ins_merge,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,
      rest_cons (ins a f),pre_ins,rest_sub,Pi.sub_apply]
    change f ((a+x)::w) - signedRest (pre a f) (x::w) - _ + _ = _
    rw [rest_cons]
    have t := ih (pre x f)
    simp only [pre] at t ⊢
    omega

lemma duo_rest (a b : G) (f : Test G) (w : Word G) :
    duo a b (signedRest f) w - signedRest (duo a b f) w = ins (a+b) f w - ins a f w := by
  induction w generalizing f with
  | nil => simp [duo,signedRest,ins]
  | cons x w ih =>
    rw [duo,pre_rest a,ins_sub,Pi.sub_apply,ins_merge,Pi.sub_apply,Pi.add_apply,merge,merge,
      ins.eq_2 b f,pre_rest x,duo_sub,Pi.sub_apply,duo_merge,Pi.sub_apply,Pi.add_apply,
      rest_cons,pre_duo,rest_add,Pi.add_apply,ins.eq_2 (a+b),ins.eq_2 a]
    have t := ins_rest b (pre a f) (x::w)
    rw [rest_cons] at t
    have q := ih (pre x f)
    rw [add_comm b a]
    simp only [pre] at t q ⊢
    omega

omit [AddCommGroup G] in
lemma ins_drop (a : G) (f : Test G) (w : Word G) :
    ins a (dropHead f) w + dropHead (ins a f) w = f w := by
  cases w <;> simp [ins,dropHead,pre_drop]

omit [AddCommGroup G] in
lemma duo_drop (a b : G) (f : Test G) (w : Word G) :
    duo a b (dropHead f) w - dropHead (duo a b f) w = ins b f w := by
  cases w <;> simp [duo,dropHead,pre_drop,ins]

lemma signed_as (f : Test G) : signed f = dropHead f - signedRest f := by
  funext w
  cases w <;> simp [signed,dropHead,signedRest]

lemma ins_signed (a : G) (f : Test G) : ins a (signed f) = -signed (ins a f) := by
  funext w
  rw [signed_as,signed_as,ins_sub,Pi.sub_apply,Pi.neg_apply,Pi.sub_apply]
  have h := ins_rest a f w
  have t := ins_drop a f w
  omega

lemma duo_signed (a b : G) (f : Test G) (w : Word G) :
    duo a b (signed f) w = signed (duo a b f) w + (ins a f w + ins b f w - ins (a+b) f w) := by
  rw [signed_as,signed_as,duo_sub,Pi.sub_apply,Pi.sub_apply]
  have h := duo_rest a b f w
  have t := duo_drop a b f w
  omega

end CyclicBar.Geo
