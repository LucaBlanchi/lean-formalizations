module

public import Proofs.Cross.Algebra

/-! The ordinary boundary formula for the signed staircase. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

namespace Stair
variable {α β D E : Type} [AddCommGroup D] [AddCommGroup E]


lemma stairs_alt (f : List (α × β) → D) (xs : List α) (ys : List β)
    (e : 2 < xs.length+ys.length) :
    stairs (alt f) xs ys = alt (fun u => stairs f u ys) xs +
      twist (xs.length-1) (alt (fun v => stairs f xs v) ys) := by
  induction xs generalizing f ys with
  | nil => simp [alt,alt_vanish]
  | cons x xs l =>
    induction ys generalizing f with
    | nil => simp [alt,alt_vanish]
    | cons y ys r =>
      by_cases a : xs = []
      · subst xs
        rw [left_single _ _ _ (by simp),alt_map]
        have h : alt (fun u => stairs f u (y::ys)) [x] = 0 := by simp [alt]
        rw [h,zero_add,show [x].length-1 = 0 from rfl,twist_zero]
        have w : alt (fun u => f (u.map (Prod.mk x))) (y::ys) =
            alt (fun u => stairs f [x] u) (y::ys) := by
          apply alt_eq
          intro u t
          exact (left_single _ _ _ (by rintro rfl;simp only [List.length_cons,List.length_nil] at e t;omega)).symm
        exact w
      by_cases b : ys = []
      · subst ys
        rw [right_single _ _ _ (by simp),alt_map]
        have h : alt (fun v => stairs f (x::xs) v) [y] = 0 := by simp [alt]
        rw [h,twist_nil,add_zero]
        apply alt_eq
        intro u t
        exact (right_single _ _ _ (by rintro rfl;simp only [List.length_cons,List.length_nil] at e t;omega)).symm
      have i : 0 < xs.length := List.length_pos_iff.mpr a
      have j : 0 < ys.length := List.length_pos_iff.mpr b
      let g := fun w => f ((x,y)::w)
      have t := l g (y::ys) (by simp;omega)
      have v := r g (by simp;omega)
      rw [stairs_alt_step _ _ _ _ _ (.inl a)]
      dsimp only
      rw [t,v,alt.eq_2 (fun u => stairs f u (y::ys)),alt.eq_2 (fun u => stairs f (x::xs) u),
        alt_left _ _ _ _ _ b,alt_right _ _ _ _ _ a]
      rw [alt.eq_2 (fun v => stairs g xs v),alt.eq_2 (fun u => stairs g u ys)]
      have q (z : D) : twist xs.length z = -twist (xs.length-1) z := by
        rw [←twist_succ,Nat.sub_add_cancel i]
      simp only [List.length_cons,Nat.add_sub_cancel,twist_sub,twist_add,twist_twice]
      simp only [q,g]
      abel

end Stair

end CyclicBar.Geo
