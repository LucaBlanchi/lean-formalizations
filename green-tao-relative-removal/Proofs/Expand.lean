module
public import Proofs.Doubling
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter Topology
variable {J : Type} [Fintype J] [DecidableEq J] {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
variable {F : Filter ℕ} {m f : ∀ n, Family J (X n)} {i : J} {P : Pattern J}


structure LinearForms (F : Filter ℕ) (m : ∀ n, Family J (X n)) : Prop where
  nn : ∀ n i x, 0 ≤ m n i x
  face : ∀ n i, Face i (m n i)
  lin : ∀ P : Pattern J, Valid P → Tendsto (fun n => val P (m n)) F (𝓝 1)

def signed (P : Pattern J) (m : ∀ n, Family J (X n)) (i : J)
    (A : Finset (Finset J)) (n : ℕ) :=
  𝔼 p, many P (m n) p * ∏ S ∈ A, (m n i (mix p S) - 1)

theorem single_mul {Y : Type} (P : Pattern J) (m : Family J Y) (i : J)
    {S : Finset J} (k : S ∉ P i) (p : Pair J Y) :
    many (update P i (insert S (P i))) m p = many P m p * m i (mix p S) := by
  rw [many_split _ _ i, many_split P _ i]
  have e : other (update P i (insert S (P i))) m i p = other P m i p :=
    prod_congr rfl fun j hj => by simp [copies,update_of_ne (mem_erase.mp hj).1]
  rw [e]
  simp only [copies,update_self,prod_insert k]
  ring

omit [∀ n, Nonempty (X n)] in theorem expansion (l : LinearForms F m) (i : J) (A : Finset (Finset J)) (p : Valid P)
    (a : ∀ S ∈ A, i ∉ S) (d : Disjoint A (P i)) :
    Tendsto (signed P m i A) F (𝓝 (if A = ∅ then 1 else 0)) := by
  induction A using Finset.induction_on generalizing P with
  | empty => unfold signed; simpa [val] using l.lin P p
  | @insert S A hs ih =>
    obtain ⟨k,d'⟩ := disjoint_insert_left.mp d
    let T := update P i (insert S (P i))
    have y : Valid T := by
      intro j E he
      by_cases h : j = i
      · subst j
        simp only [T,update_self,mem_insert] at he
        rcases he with rfl|b
        · exact a _ (mem_insert_self _ _)
        exact p _ _ b
      rw [show T j = P j from update_of_ne h _ _] at he
      exact p _ _ he
    have sub : ∀ E ∈ A, i ∉ E := fun E h => a E (mem_insert_of_mem h)
    have z : Disjoint A (T i) := by simpa [T,disjoint_insert_right,hs] using d'
    have r := (ih y sub z).sub (ih p sub d')
    rw [sub_self] at r
    simp only [insert_ne_empty,ite_false]
    convert r using 1
    ext n
    simp only [signed,← expect_sub_distrib,T,single_mul _ _ i k,prod_insert hs]
    exact expect_congr rfl fun _ _ => by ring

theorem sq_zero {a b : ℕ → ℝ} (t : Tendsto b F (𝓝 0)) (h : ∀ n, (a n)^2 ≤ b n) :
    Tendsto a F (𝓝 0) := by
  have p := (squeeze_zero (fun n => sq_nonneg (a n)) h t).sqrt
  simp only [Real.sqrt_zero,Real.sqrt_sq_eq_abs] at p
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using p.neg) p
    (fun n => neg_abs_le _) (fun n => le_abs_self _)
end SimplexRemoval.Box
