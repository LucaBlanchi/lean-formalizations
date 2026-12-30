module

public import Proofs.Cross.Alt

/-! Recursive signed paths on the grid of vertices. -/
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


def stairs : (List (α × β) → D) → List α → List β → D
  | _,[],_ => 0
  | _,_,[] => 0
  | f,[x],[y] => f [(x,y)]
  | f,x::xs,y::ys =>
    stairs (fun w => f ((x,y)::w)) xs (y::ys) +
      twist xs.length (stairs (fun w => f ((x,y)::w)) (x::xs) ys)
termination_by _ xs ys => xs.length + ys.length

variable (f : List (α × β) → D) (x : α) (y : β) (xs : List α) (ys : List β)

@[simp] lemma left_empty : stairs f [] ys = 0 := by rw [stairs]
@[simp] lemma right_empty : stairs f xs [] = 0 := by cases xs <;> rw [stairs];simp
@[simp] lemma single : stairs f [x] [y] = f [(x,y)] := by rw [stairs]

lemma step (e : xs ≠ [] ∨ ys ≠ []) : stairs f (x::xs) (y::ys) =
    stairs (fun w => f ((x,y)::w)) xs (y::ys) +
      twist xs.length (stairs (fun w => f ((x,y)::w)) (x::xs) ys) := by
  cases xs <;> cases ys <;> first | simp at e;done | rw [stairs.eq_4];simp

lemma left_single (v : List β) (e : v ≠ []) :
    stairs f [x] v = f (v.map (Prod.mk x)) := by
  induction v generalizing f with
  | nil => contradiction
  | cons y ys ih =>
    by_cases q : ys = []
    · subst ys;rw [single];rfl
    rw [step _ _ _ _ _ (.inr q),ih _ q]
    simp

lemma right_single (v : List α) (e : v ≠ []) :
    stairs f v [y] = f (v.map (fun x => (x,y))) := by
  induction v generalizing f with
  | nil => contradiction
  | cons x xs ih =>
    by_cases q : xs = []
    · subst xs;rw [single];rfl
    rw [step _ _ _ _ _ (.inl q),ih _ q]
    simp

lemma stairs_map (g : D →+ E) :
    g (stairs f xs ys) = stairs (fun w => g (f w)) xs ys := by
  induction xs generalizing f ys with
  | nil => simp
  | cons x xs l =>
    induction ys generalizing f with
    | nil => simp
    | cons y ys r =>
      by_cases e : xs ≠ [] ∨ ys ≠ []
      · rw [step _ _ _ _ _ e,step _ _ _ _ _ e,map_add,twist,map_zsmul,l,r];rfl
      push Not at e
      simp [e]

lemma stairs_eq (g : List (α × β) → D)
    (e : ∀ w, w.length+1 = xs.length + ys.length → f w = g w) :
    stairs f xs ys = stairs g xs ys := by
  induction xs generalizing f g ys with
  | nil => simp
  | cons x xs l =>
    induction ys generalizing f g with
    | nil => simp
    | cons y ys r =>
      by_cases q : xs ≠ [] ∨ ys ≠ []
      · rw [step _ _ _ _ _ q,step _ _ _ _ _ q]
        exact congrArg₂ (· + ·) (l _ _ _ fun w h => e _ (by simp at *;omega))
          (congrArg _ (r _ _ fun w h => e _ (by simp at *;omega)))
      push Not at q
      simp only [q.1,q.2,single]
      exact e _ (by simp [q])

end Stair

end CyclicBar.Geo
