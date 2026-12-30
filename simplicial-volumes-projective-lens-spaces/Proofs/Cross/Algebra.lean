module

public import Proofs.Cross.Stairs

/-! Moving deletion through a horizontal or vertical step. -/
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


variable (f g : List (α × β) → D) (x : α) (y : β) (xs : List α) (ys : List β)

lemma stairs_sub : stairs (fun w => f w - g w) xs ys = stairs f xs ys - stairs g xs ys := by
  induction xs generalizing f g ys with
  | nil => simp
  | cons x xs l =>
    induction ys generalizing f g with
    | nil => simp
    | cons y ys r =>
      by_cases q : xs ≠ [] ∨ ys ≠ []
      · let a := fun w => f ((x,y)::w)
        let b := fun w => g ((x,y)::w)
        rw [step _ _ _ _ _ q,step f _ _ _ _ q,step g _ _ _ _ q,
          l a b (y::ys),r a b,twist_sub,sub_add_sub_comm]
      push Not at q
      simp [q]

lemma stairs_alt_step (q : xs ≠ [] ∨ ys ≠ []) :
    stairs (alt f) (x::xs) (y::ys) =
      let g := fun w => f ((x,y)::w)
      (stairs f xs (y::ys) - stairs (alt g) xs (y::ys)) +
      twist xs.length (stairs f (x::xs) ys - stairs (alt g) (x::xs) ys) := by
  rw [step _ _ _ _ _ q]
  simp only [alt]
  rw [stairs_sub,stairs_sub]

lemma alt_left (h : ys ≠ []) :
    alt (fun u => stairs f (x::u) (y::ys)) xs =
      let g := fun w => f ((x,y)::w)
      alt (fun u => stairs g u (y::ys)) xs +
      twist (xs.length-1) (alt (fun u => stairs g (x::u) ys) xs) := by
  dsimp only
  rw [←alt_twist,←alt_add]
  apply alt_eq
  intro u e
  rw [step f _ _ _ _ (.inr h),←e,Nat.add_sub_cancel]

lemma alt_right (h : xs ≠ []) :
    alt (fun v => stairs f (x::xs) (y::v)) ys =
      let g := fun w => f ((x,y)::w)
      alt (fun v => stairs g xs (y::v)) ys +
      twist xs.length (alt (fun v => stairs g (x::xs) v) ys) := by
  dsimp only
  rw [←alt_twist,←alt_add]
  exact alt_eq _ _ _ fun v _ => step _ _ _ _ _ (.inl h)

end Stair

end CyclicBar.Geo
