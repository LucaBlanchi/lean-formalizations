module

public import Proofs.Cross.Leibniz

/-! Counting the paths with a general subadditive cost. -/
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


variable {Q : Type} [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

omit [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q] in
lemma twist_cost (ω : D → Q) (h : ∀ x, ω (-x) = ω x) (n : ℕ) (x : D) :
    ω (twist n x) = ω x := by
  induction n with
  | zero => rw [twist_zero]
  | succ n ih => rw [twist_succ,h,ih]

lemma stairs_cost (ω : D → Q) (h : ∀ x, ω (-x) = ω x) (u : ∀ x y, ω (x+y) ≤ ω x + ω y)
    (f : List (α × β) → D) (t : Q) (e : ∀ w, ω (f w) ≤ t) (x : α) (xs : List α)
    (y : β) (ys : List β) :
    ω (stairs f (x::xs) (y::ys)) ≤ (xs.length+ys.length).choose ys.length • t := by
  induction xs generalizing f x y ys with
  | nil =>
    rw [left_single _ _ _ (by simp)]
    simpa using e ((y::ys).map (Prod.mk x))
  | cons a xs l =>
    induction ys generalizing f y with
    | nil =>
      rw [right_single _ _ _ (by simp)]
      simpa using e ((x::a::xs).map fun i => (i,y))
    | cons b ys r =>
      let g := fun w => f ((x,y)::w)
      have v : ∀ w, ω (g w) ≤ t := fun _ => e _
      have i := l g v a y (b::ys)
      have j := r g v b
      rw [step _ _ _ _ _ (.inl (by simp))]
      refine (u _ _).trans ?_
      rw [twist_cost ω h]
      simp only [List.length_cons] at i j ⊢
      rw [show (xs.length+1+(ys.length+1)) = (xs.length+1+ys.length)+1 by omega,
        Nat.choose_succ_succ,add_nsmul,add_comm]
      rw [show xs.length+(ys.length+1) = xs.length+1+ys.length by omega] at i
      exact add_le_add j i

lemma stairs_bound (ω : D → Q) (h : ∀ x, ω (-x) = ω x) (u : ∀ x y, ω (x+y) ≤ ω x + ω y)
    (f : List (α × β) → D) (t : Q) (e : ∀ w, ω (f w) ≤ t)
    (x : Fin (m+1) → α) (y : Fin (n+1) → β) :
    ω (stairs f (List.ofFn x) (List.ofFn y)) ≤ (m+n).choose n • t := by
  rw [List.ofFn_succ,List.ofFn_succ (f:=y)]
  simpa only [List.length_ofFn] using stairs_cost ω h u f t e (x 0)
    (List.ofFn fun i => x i.succ) (y 0) (List.ofFn fun i => y i.succ)

end Stair

end CyclicBar.Geo
