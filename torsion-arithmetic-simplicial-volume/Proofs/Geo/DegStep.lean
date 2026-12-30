module

public import Proofs.Geo.Repeated

/-! A coboundary that removes the next degeneracy. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

def prior (f : X _⦋m+1⦌ → R) (k : ℕ) :=
  ∀ (n : ℕ) (x : X _⦋n⦌) (a : ⦋m+1⦌ ⟶ ⦋n⦌) (j : ℕ),
    j < k → Repeats a j → f (act x a) = 0

def insertPair (f : X _⦋m+1⦌ → R) (k : ℕ) (x : X _⦋m⦌) :=
  f (act x (dup m k))

lemma join_sums (A B : ℕ → R) (l : k ≤ m) (t : ∑ i ∈ range (m+3), A i = 0)
    (u : ∀ i < k, A i = 0) (v : ∀ i < k, B i = 0)
    (q : ∀ i, k ≤ i → i < m+2 → A (i+1) + B i = 0) :
    ∑ i ∈ range (m+2), B i = A k := by
  let C : ℕ → R := fun i => Nat.casesOn i 0 B
  have g : ∑ i ∈ range (m+3), C i = ∑ i ∈ range (m+2), B i := by
    rw [sum_range_succ']
    exact add_zero _
  rw [←g,←zero_add (∑ i ∈ range (m+3), C i),←t,←sum_add_distrib,
    sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [show C k = 0 by cases k with
                         | zero => rfl
                         | succ j => exact v j (by omega),add_zero]
  intro i hi h
  have s := mem_range.mp hi
  cases i with
  | zero => exact (add_zero _).trans (u 0 (by omega))
  | succ i =>
    by_cases b : k ≤ i
    · exact q i b (by omega)
    rw [u _ (by omega),zero_add];exact v i (by omega)

lemma correction {f : X _⦋m+1⦌ → R} (c : Closed R f) (p : prior f k)
    (l : k ≤ m) (x : X _⦋n⦌) (a : ⦋m+1⦌ ⟶ ⦋n⦌) (r : Repeats a k) :
    δ R (insertPair f k) (act x a) = (-1:R)^k * f (act x a) := by
  let A (i : ℕ) := (-1:R)^i * f (act x (skip (m+1) i ≫ dup (m+1) k ≫ a))
  let B (i : ℕ) := (-1:R)^i * f (act x (dup m k ≫ skip m i ≫ a))
  have g : ∑ i ∈ range (m+3), A i = 0 := by
    apply Eq.trans _ (c (act x (dup (m+1) k ≫ a)))
    refine sum_congr rfl fun i _ => ?_
    erw [act_face x (d:=m+1) (dup (m+1) k ≫ a)]
    rfl
  have j : δ R (insertPair f k) (act x a) = ∑ i ∈ range (m+2), B i := by
    refine sum_congr rfl fun i _ => ?_
    erw [act_face x (d:=m) a,insertPair,act_twice]
    rfl
  rw [j,join_sums A B l g]
  · unfold A
    rw [←Category.assoc,erase_first (by omega),Category.id_comp]
  · intro i e
    unfold A
    rw [p _ x _ _ (by omega : k-1 < k) (before_dup l e),mul_zero]
  · intro i e
    unfold B
    rw [p _ x _ _ (by omega : k-1 < k) (preceding l e le_rfl r),mul_zero]
  intro i b t
  unfold A B
  rw [pow_succ,mul_neg_one,neg_mul,neg_add_eq_zero,←Category.assoc]
  rcases b.eq_or_lt with rfl|u
  · rw [erase_second (by omega),Category.id_comp,again l r]
  rw [after_dup l u t,Category.assoc]

end External

end CapVolume
