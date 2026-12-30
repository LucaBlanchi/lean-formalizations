module

public import Proofs.Geo.Gap

/-! Signed insertion of a letter or a pair, dual to the shuffle product. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


variable {G : Type} [AddCommGroup G]

abbrev Test (G : Type) := Word G → ℤ

def pre (a : G) (f : Test G) : Test G := fun w => f (a::w)

def merge (a : G) (f : Test G) : Test G
  | [] => f []
  | b::w => f ((a+b)::w)

def dropHead (f : Test G) : Test G
  | [] => 0
  | _::w => f w

def ins (a : G) (f : Test G) : Test G
  | [] => f [a]
  | x::w => f (a::x::w) - ins a (pre x f) w

def duo (a b : G) (f : Test G) : Test G
  | [] => f [a,b]
  | x::w => ins b (pre a f) (x::w) + duo a b (pre x f) w

variable (a b x : G) (f g : Test G)

lemma pre_rest : pre x (signedRest f) = merge x f - signedRest (pre x f) := by
  funext w
  cases w <;> simp [pre,signedRest,merge]; rfl

omit [AddCommGroup G] in
lemma pre_ins : pre x (ins a f) = pre x (pre a f) - ins a (pre x f) := by
  funext w;exact ins.eq_2 a f x w

omit [AddCommGroup G] in
lemma pre_duo : pre x (duo a b f) = pre x (ins b (pre a f)) + duo a b (pre x f) := by
  funext w;exact duo.eq_2 a b f x w

lemma pre_merge : pre b (merge a f) = pre (a+b) f := rfl

omit [AddCommGroup G] in
lemma pre_drop : pre x (dropHead f) = f := rfl

lemma rest_sub : signedRest (f-g) = signedRest f - signedRest g := by
  funext w
  induction w generalizing f g with
  | nil => simp [signedRest]
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      simp only [signedRest,Pi.sub_apply]
      have t := ih (pre a f) (pre a g)
      change signedRest (fun z => f (a::z) - g (a::z)) (b::w) =
        signedRest (fun z => f (a::z)) (b::w) - signedRest (fun z => g (a::z)) (b::w) at t
      rw [t];ring

lemma rest_add : signedRest (f+g) = signedRest f + signedRest g := by
  have t := rest_sub (f+g) g
  rw [add_sub_cancel_right] at t
  exact (eq_sub_iff_add_eq.mp t).symm

omit [AddCommGroup G] in
lemma ins_sub : ins a (f-g) = ins a f - ins a g := by
  funext w
  induction w generalizing f g with
  | nil => rfl
  | cons a' w ih =>
    have t : pre a' (f-g) = pre a' f - pre a' g := rfl
    simp only [ins,Pi.sub_apply,t,ih]
    ring

omit [AddCommGroup G] in
lemma ins_add : ins a (f+g) = ins a f + ins a g := by
  have t := ins_sub a (f+g) g
  rw [add_sub_cancel_right] at t
  exact (eq_sub_iff_add_eq.mp t).symm

omit [AddCommGroup G] in
lemma duo_sub : duo a b (f-g) = duo a b f - duo a b g := by
  funext w
  induction w generalizing f g with
  | nil => rfl
  | cons a' w ih =>
    have t (u : G) : pre u (f-g) = pre u f - pre u g := rfl
    rw [duo,Pi.sub_apply,duo,duo,t,t,ins_sub,ih,Pi.sub_apply,Pi.sub_apply]
    ring

lemma ins_merge : ins a (merge x f) = pre (a+x) f + merge x (ins a f) - merge x (pre a f) := by
  funext w
  cases w with
  | nil => simp [ins,merge,pre,add_comm]
  | cons y w =>
    simp only [ins,merge,pre_merge,Pi.add_apply,Pi.sub_apply]
    simp [pre,add_comm x a]
    ring

lemma duo_merge : duo a b (merge x f) =
    ins b (pre (a+x) f) + merge x (duo a b f) - merge x (ins b (pre a f)) := by
  funext w
  cases w with
  | nil => simp [duo,ins,merge,pre,add_comm]
  | cons y w =>
    rw [duo,pre_merge,pre_merge,Pi.sub_apply,Pi.add_apply,merge,merge,duo,add_comm x a]
    ring

end CyclicBar.Geo
