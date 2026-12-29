module
public import Proofs.CS
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]

abbrev Family (J X : Type) := J → (J → X) → ℝ
abbrev Pattern (J : Type) := J → Finset (Finset J)
def Valid (P : Pattern J) := ∀ i, ∀ S ∈ P i, i ∉ S
def Fresh (P : Pattern J) (j : J) := ∀ i, ∀ S ∈ P i, j ∉ S
def Face (j : J) (f : (J → X) → ℝ) := ∀ x z, f (update x j z) = f x
def mix (p : Pair J X) (S : Finset J) (i : J) := if i ∈ S then p.2 i else p.1 i
def copies (P : Pattern J) (f : Family J X) (i : J) (p : Pair J X) :=
  ∏ S ∈ P i, f i (mix p S)
def many (P : Pattern J) (f : Family J X) (p : Pair J X) := ∏ i, copies P f i p
def other (P : Pattern J) (f : Family J X) (j : J) (p : Pair J X) :=
  ∏ i ∈ univ.erase j, copies P f i p
def step (P : Pattern J) (j i : J) :=
  if i = j then P i else P i ∪ (P i).image (insert j)
def alone (P : Pattern J) (j i : J) := if i = j then P i else ∅

variable {P : Pattern J} {j : J} {f m : Family J X}
omit [Fintype X] [Nonempty X]
section
omit [Fintype J]
theorem cp_skip (s : Valid P) (h : Face j (f j)) : Skip j (copies P f j) := by
  intro p x
  apply prod_congr rfl
  intro S hs
  have e : mix (put j p x) S = update (mix p S) j x := by
    funext a
    by_cases b : a = j
    · simp [mix,put,b,s j S hs]
    simp [mix,put,b]
  rw [e,h _ _]

theorem skip_eq {p q : Pair J X} {S : Finset J} (h : j ∉ S)
    (b : p.1 = q.1) (t : ∀ i, i ≠ j → p.2 i = q.2 i) : mix p S = mix q S := by
  funext i
  by_cases e : i = j
  · simp [mix,e,h,b]
  simp [mix,t i e,b]

theorem switch_mix (p : Pair J X) {S : Finset J} (a : j ∉ S) :
    mix (flip j p) S = mix p (insert j S) := by
  funext i
  by_cases e : i = j
  · simp [mix,flip,e,a]
  simp [mix,flip,e]

theorem cp_flip (h : Fresh P j) (b : Face j (m j)) (p : Pair J X) :
    copies P m j (flip j p) = copies P m j p := by
  apply prod_congr rfl
  intro S a
  have k : mix p (insert j S) = update (mix p S) j (p.2 j) := by
    funext i
    by_cases e : i = j <;> simp [mix,e]
  rw [switch_mix p (h j S a),k,b _ _]

theorem cp_bound (P : Pattern J) (b : ∀ x, |f j x| ≤ m j x) (p : Pair J X) :
    |copies P f j p| ≤ copies P m j p := by
  unfold copies
  rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => b _)
end

theorem other_eq (h : Fresh P j) (f : Family J X) {p q : Pair J X}
    (b : p.1 = q.1) (t : ∀ i, i ≠ j → p.2 i = q.2 i) :
    other P f j p = other P f j q := by
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  exact fun S hs => congrArg (f i) (skip_eq (h i S hs) b t)

theorem alone_eq (P : Pattern J) (m : Family J X) (j : J) (p : Pair J X) :
    many (alone P j) m p = copies P m j p := by
  rw [many,prod_eq_single j]
  · simp [alone,copies]
  · intro i _ ne
    simp [alone,ne,copies]
  simp
end SimplexRemoval.Box
