module

public import Matrices.ExceptionalRegular
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

namespace Matrices

open MvPolynomial Finset
open scoped Polynomial
variable {K ι : Type*} [Field K]

noncomputable def exceptionalProbe (p : K[X]) (i : ι) : MvPolynomial ι K :=
  Polynomial.aeval (X i) p

theorem exceptionalProbe_eval (p : K[X]) (i : ι) (x : ι → K) :
    eval x (exceptionalProbe p i) = p.eval (x i) := by
  unfold exceptionalProbe
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | monomial n a _ => simp

theorem exceptionalProbe_degree (p : K[X]) (i : ι) :
    (exceptionalProbe p i).totalDegree ≤ p.natDegree := by
  unfold exceptionalProbe
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  rw [map_mul, Polynomial.aeval_C,Polynomial.aeval_X_pow]
  refine (totalDegree_mul _ _).trans ?_
  simpa using Nat.le_of_lt_succ (mem_range.mp hj)

theorem exceptionalProbe_deriv [DecidableEq ι] (p : K[X]) (i j : ι) :
    pderiv j (exceptionalProbe p i) =
      if i = j then exceptionalProbe p.derivative i else 0 := by
  unfold exceptionalProbe
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp,hq,Polynomial.derivative_add,map_add]
    split <;> simp
  | monomial n a _ =>
    by_cases h : i = j
    · subst j
      simp
    simp [pderiv_X_of_ne h,h]

end Matrices

namespace Matrices

open Polynomial Finset
variable {K ι : Type*} [Field K]

abbrev CriticalIndex (ι : Type*) := Fin 2 ⊕ ι

noncomputable def exceptionalPencil (p : K[X]) (l : ℕ) (a b : K) :=
  p + C a * X + C b * X^l

noncomputable def exceptionalJet (p : K[X]) (l k : ℕ) (i : ι) :
    MvPolynomial (CriticalIndex ι) K :=
  exceptionalProbe (derivative^[k] p) (.inr i) +
    MvPolynomial.X (.inl 0) * exceptionalProbe (derivative^[k] X) (.inr i) +
    MvPolynomial.X (.inl 1) * exceptionalProbe (derivative^[k] (X^l)) (.inr i)

theorem exceptionalJet_eval (p : K[X]) (l k : ℕ) (i : ι) (x : CriticalIndex ι → K) :
    MvPolynomial.eval x (exceptionalJet p l k i) =
      (derivative^[k] (exceptionalPencil p l (x (.inl 0)) (x (.inl 1)))).eval (x (.inr i)) := by
  have ha (u v : K[X]) : derivative^[k] (u+v) = derivative^[k] u + derivative^[k] v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  simp [exceptionalJet,exceptionalProbe_eval,exceptionalPencil,ha,iterate_derivative_C_mul]

theorem exceptionalJet_degree {n : ℕ} (p : K[X]) (l k : ℕ) (i : ι) (hl : 1 ≤ l)
    (hu : l ≤ n) (hp : p.natDegree ≤ n) :
    (exceptionalJet p l k i).totalDegree ≤ n+1 := by
  have hh (q : K[X]) (hq : q.natDegree ≤ n) :
      (exceptionalProbe (derivative^[k] q) (Sum.inr i : CriticalIndex ι)).totalDegree ≤ n :=
    (exceptionalProbe_degree _ _).trans ((natDegree_iterate_derivative q k).trans
      ((Nat.sub_le _ _).trans hq))
  unfold exceptionalJet
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le
    ((MvPolynomial.totalDegree_add _ _).trans (max_le ((hh p hp).trans (Nat.le_succ n)) ?_)) ?_)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X,add_comm]
    exact Nat.add_le_add_right (hh X (by simpa using hl.trans hu)) _
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X,add_comm]
    exact Nat.add_le_add_right (hh (X^l) (by simpa using hu)) _

theorem exceptionalJet_point [DecidableEq ι] (p : K[X]) (l k : ℕ) (i j : ι) :
    MvPolynomial.pderiv (.inr j) (exceptionalJet p l k i) =
      if i = j then exceptionalJet p l (k+1) i else 0 := by
  simp only [exceptionalJet,map_add,MvPolynomial.pderiv_mul,exceptionalProbe_deriv,
    MvPolynomial.pderiv_X_of_ne (Sum.inl_ne_inr),Function.iterate_succ_apply',
    Sum.inr.injEq,zero_mul,zero_add]
  split <;> simp

theorem exceptionalJet_left [DecidableEq ι] (p : K[X]) (l k : ℕ) (i : ι) :
    MvPolynomial.pderiv (.inl 0) (exceptionalJet p l k i) =
      exceptionalProbe (derivative^[k] X) (.inr i) := by
  simp [exceptionalJet,exceptionalProbe_deriv,
    MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inl (1:Fin 2) : CriticalIndex ι) ≠ .inl 0)]

theorem exceptionalJet_right [DecidableEq ι] (p : K[X]) (l k : ℕ) (i : ι) :
    MvPolynomial.pderiv (.inl 1) (exceptionalJet p l k i) =
      exceptionalProbe (derivative^[k] (X^l)) (.inr i) := by
  simp [exceptionalJet,exceptionalProbe_deriv,
    MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inl (0:Fin 2) : CriticalIndex ι) ≠ .inl 1)]

end Matrices

namespace Matrices
open MvPolynomial Finset
open scoped Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem exceptional_jacobian {n l : ℕ} (p : K[X]) (k : ι → ℕ)
    (hl : 1 ≤ l) (hu : l ≤ n) (hp : p.natDegree ≤ n)
    (A : Fin 2 → MvPolynomial (CriticalIndex ι) K)
    (ha : ∀ i, (A i).totalDegree ≤ n+1)
    (S : Finset (CriticalIndex ι → K))
    (hA : ∀ x ∈ S, ∀ i, eval x (A i) = 0)
    (hb : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l (k i) i) = 0)
    (hc : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l (k i+1) i) ≠ 0)
    (hd : ∀ x ∈ S, ∀ i j, eval x (pderiv (.inr j) (A i)) = 0)
    (he : ∀ x ∈ S,
      eval x (pderiv (.inl 0) (A 0)) * eval x (pderiv (.inl 1) (A 1)) -
      eval x (pderiv (.inl 1) (A 0)) * eval x (pderiv (.inl 0) (A 1)) ≠ 0) :
    S.card ≤ ((2+Fintype.card ι)*(n+1)+1)^(2+Fintype.card ι) := by
  let f : CriticalIndex ι → MvPolynomial (CriticalIndex ι) K :=
    Sum.elim A (fun i => exceptionalJet p l (k i) i)
  have hf (i : CriticalIndex ι) : (f i).totalDegree ≤ n+1 := by
    cases i with
    | inl i => exact ha i
    | inr i => exact exceptionalJet_degree p _ _ i hl hu hp
  have hz x (hx : x ∈ S) (i : CriticalIndex ι) : eval x (f i) = 0 := by
    cases i with
    | inl i => exact hA x hx i
    | inr i => exact hb x hx i
  have hJ x (hx : x ∈ S) :
      (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0 := by
    let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => eval x (pderiv (.inl j) (A i))
    let C : Matrix ι (Fin 2) K :=
      Matrix.of fun i j => eval x (pderiv (.inl j) (exceptionalJet p l (k i) i))
    let d (i : ι) := eval x (exceptionalJet p l (k i+1) i)
    have hM : (Matrix.of fun i j => eval x (pderiv j (f i))) =
        Matrix.fromBlocks B 0 C (Matrix.diagonal d) := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr j => exact hd x hx i j
      | inr i =>
        cases j with
        | inl j => rfl
        | inr j =>
          by_cases hij : i = j <;> simp [f,d,exceptionalJet_point,hij]
    rw [hM,Matrix.det_fromBlocks_zero₁₂,Matrix.det_diagonal,Matrix.det_fin_two]
    exact mul_ne_zero (he x hx) (prod_ne_zero_iff.mpr (fun i _ => hc x hx i))
  simpa [CriticalIndex] using exceptional_regular_bound f hf S hz hJ

end Matrices

namespace Matrices
open MvPolynomial Finset
open scoped Polynomial

variable {K ι : Type*} [Field K] [DecidableEq ι]

noncomputable def exceptionalPairRow (p : K[X]) (l : ℕ) (u v : ι) :=
  if u = v then exceptionalJet p l 1 u else exceptionalJet p l 0 u - exceptionalJet p l 0 v

theorem exceptionalPairRow_degree {n : ℕ} (p : K[X]) (l : ℕ) (u v : ι)
    (hl : 1 ≤ l) (hu : l ≤ n) (hp : p.natDegree ≤ n) :
    (exceptionalPairRow p l u v).totalDegree ≤ n+1 := by
  unfold exceptionalPairRow
  split
  · exact exceptionalJet_degree p _ _ _ hl hu hp
  · exact (totalDegree_sub _ _).trans (max_le (exceptionalJet_degree p _ _ _ hl hu hp)
      (exceptionalJet_degree p _ _ _ hl hu hp))

theorem exceptionalPairRow_point (p : K[X]) (l : ℕ) (u v j : ι) (x : CriticalIndex ι → K)
    (hu : eval x (exceptionalJet p l 1 u) = 0)
    (hv : eval x (exceptionalJet p l 1 v) = 0)
    (huv : u = v → eval x (exceptionalJet p l 2 u) = 0) :
    eval x (pderiv (.inr j) (exceptionalPairRow p l u v)) = 0 := by
  unfold exceptionalPairRow
  split
  · rename_i h
    rw [exceptionalJet_point]
    split
    · exact huv h
    · simp
  rw [map_sub,exceptionalJet_point,exceptionalJet_point]
  split <;> split <;> simp [hu,hv]

def exceptionalPairWeight (l : ℕ) (a b : K) :=
  if l = 2 then a+b else a^2+a*b+b^2

theorem exceptionalPairRow_left (p : K[X]) (l : ℕ) (u v : ι) (x : CriticalIndex ι → K) :
    eval x (pderiv (.inl 0) (exceptionalPairRow p l u v)) =
      if u = v then 1 else x (.inr u) - x (.inr v) := by
  unfold exceptionalPairRow
  split <;> simp [exceptionalJet_left,exceptionalProbe_eval]

theorem exceptionalPairRow_right (p : K[X]) (l : ℕ) (hl : l = 2 ∨ l = 3)
    (u v : ι) (x : CriticalIndex ι → K) :
    eval x (pderiv (.inl 1) (exceptionalPairRow p l u v)) =
      (if u = v then 1 else x (.inr u) - x (.inr v)) *
        exceptionalPairWeight l (x (.inr u)) (x (.inr v)) := by
  unfold exceptionalPairRow
  rcases hl with rfl|rfl <;> split
  all_goals try subst v
  all_goals simp [exceptionalJet_right,exceptionalProbe_eval,exceptionalPairWeight]
  all_goals ring

end Matrices

namespace Matrices
open MvPolynomial Finset
open scoped Polynomial

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem exceptional_pair_bound {n l : ℕ} (p : K[X]) (k : ι → ℕ)
    (hl : l = 2 ∨ l = 3) (hu : l ≤ n) (hp : p.natDegree ≤ n)
    (u v : Fin 2 → ι) (S : Finset (CriticalIndex ι → K))
    (hA : ∀ x ∈ S, ∀ i, eval x (exceptionalPairRow p l (u i) (v i)) = 0)
    (hb : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l (k i) i) = 0)
    (hc : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l (k i+1) i) ≠ 0)
    (hd : ∀ x ∈ S, ∀ i, eval x (exceptionalJet p l 1 i) = 0)
    (he : ∀ x ∈ S, ∀ i, u i = v i → eval x (exceptionalJet p l 2 (u i)) = 0)
    (hf : ∀ x ∈ S, ∀ i, u i ≠ v i → x (.inr (u i)) ≠ x (.inr (v i)))
    (hw : ∀ x ∈ S,
      exceptionalPairWeight l (x (.inr (u 0))) (x (.inr (v 0))) ≠
      exceptionalPairWeight l (x (.inr (u 1))) (x (.inr (v 1)))) :
    S.card ≤ ((2+Fintype.card ι)*(n+1)+1)^(2+Fintype.card ι) := by
  refine exceptional_jacobian p k (by omega) hu hp
    (fun i => exceptionalPairRow p l (u i) (v i))
    (fun i => exceptionalPairRow_degree _ _ _ _ (by omega) hu hp)
    S hA hb hc ?_ ?_
  · intro x hx i j
    exact exceptionalPairRow_point _ _ _ _ _ _ (hd x hx _) (hd x hx _) (he x hx i)
  intro x hx
  let b (i : Fin 2) := if u i = v i then 1 else x (.inr (u i)) - x (.inr (v i))
  have hb' (i : Fin 2) : b i ≠ 0 := by
    unfold b
    split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (hf x hx i ‹_›)
  rw [exceptionalPairRow_left,exceptionalPairRow_right _ _ hl,
    exceptionalPairRow_right _ _ hl,exceptionalPairRow_left]
  convert (mul_ne_zero (mul_ne_zero (hb' 0) (hb' 1)) (sub_ne_zero.mpr (hw x hx).symm)) using 1
  unfold b
  ring

end Matrices
