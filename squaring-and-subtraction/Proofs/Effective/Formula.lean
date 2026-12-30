module

public import Proofs.Simulation
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Signed expressions with independent bounds on degree and coefficient norm.
A certificate only records the evaluated integer and upper bounds. -/
@[expose] public noncomputable section
namespace AMC.Effective
open Finset Polynomial Simulation

inductive Formula (S : Set ℤ) : ℤ → ℕ → ℕ → Prop
  | num (z : ℤ) : Formula S z 0 z.natAbs
  | var {x : ℤ} : x ∈ S → Formula S x 1 1
  | add {x y d f u v} : Formula S x d u → Formula S y f v →
      Formula S (x+y) (max d f) (u+v)
  | mul {x y d f u v} : Formula S x d u → Formula S y f v →
      Formula S (x*y) (d+f) (u*v)
  | weaken {x d f u v} : Formula S x d u → d ≤ f → u ≤ v → Formula S x f v

variable {S T : Set ℤ} {x y : ℤ} {d f u v B D : ℕ}

lemma Formula.neg (a : Formula S x d u) : Formula S (-x) d u := by
  simpa using a.mul (.num (-1))

lemma Formula.sub (a : Formula S x d u) (b : Formula S y f v) :
    Formula S (x-y) (max d f) (u+v) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

lemma Formula.pow (a : Formula S x d u) (n : ℕ) :
    Formula S (x^n) (d*n) (u^n) := by
  induction n with
  | zero => simpa using (Formula.num (S:=S) 1)
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.mul_succ]
    exact ih.mul a

lemma Formula.sum {α : Type} (s : Finset α) (a : α → ℤ) (w : α → ℕ)
    (h : ∀ i ∈ s, Formula S (a i) d (w i)) :
    Formula S (∑ i ∈ s, a i) d (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact (Formula.num _).weaken (by omega) (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    simpa only [max_self] using (h i (mem_insert_self _ _)).add
      (ih (fun u hu => h u (mem_insert_of_mem hu)))

lemma Formula.subst (a : Formula S x d u) (bp : 0 < B)
    (h : ∀ z ∈ S, Formula T z D B) : Formula T x (d*D) (u*B^d) := by
  induction a with
  | num z => simpa using (Formula.num (S:=T) z)
  | var hx => simpa using h _ hx
  | @add x y d f u v _ _ ax ay =>
    refine (ax.add ay).weaken (by rw [max_mul_mul_right]) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (le_max_left _ _)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (le_max_right _ _)))
  | mul _ _ ax ay =>
    rw [Nat.add_mul,pow_add,mul_mul_mul_comm]
    exact ax.mul ay
  | weaken _ l k ih =>
    exact ih.weaken (Nat.mul_le_mul_right _ l) (Nat.mul_le_mul k (Nat.pow_le_pow_right bp l))

lemma Formula.bound (a : Formula S x d u) (bp : 0 < B)
    (h : ∀ z ∈ S, z.natAbs ≤ B) : x.natAbs ≤ u*B^d := by
  induction a with
  | num z => simp
  | var hx => simpa using h _ hx
  | add _ _ ax ay =>
    rw [Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      (ax.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (le_max_left _ _))))
      (ay.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (le_max_right _ _)))))
  | mul _ _ ax ay =>
    rw [Int.natAbs_mul,pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul ax ay
  | weaken _ l k ih => exact ih.trans (Nat.mul_le_mul k (Nat.pow_le_pow_right bp l))

lemma Formula.split {z : ℤ} (a : Formula (insert z S) x d u) :
    ∃ (p : ℤ[X]) (q : ℕ[X]), p.eval z = x ∧ p.natDegree ≤ d ∧ q.eval 1 ≤ u ∧
      ∀ i, Formula S (p.coeff i) d (q.coeff i) := by
  induction a with
  | num y =>
    refine ⟨C y,C y.natAbs,by simp,by simp,by simp,fun i => ?_⟩
    rw [coeff_C,coeff_C]
    split
    · exact .num _
    exact (Formula.num _).weaken le_rfl (by simp)
  | @var x hx =>
    rcases hx with rfl|hx
    · refine ⟨X,X,by simp,by simp,by simp,fun i => ?_⟩
      rw [coeff_X,coeff_X]
      split <;> exact (Formula.num _).weaken (by decide) (by simp)
    refine ⟨C x,C 1,by simp,by simp,by simp,fun i => ?_⟩
    rw [coeff_C,coeff_C]
    split
    · exact .var hx
    exact (Formula.num _).weaken (by decide) (by simp)
  | add _ _ ax ay =>
    obtain ⟨p,q,e,l,w,c⟩ := ax
    obtain ⟨r,s,a,b,m,g⟩ := ay
    refine ⟨p+r,q+s,by rw [eval_add,e,a],(natDegree_add_le _ _).trans (max_le_max l b),
      by rw [eval_add];exact Nat.add_le_add w m,fun i => ?_⟩
    rw [coeff_add,coeff_add]
    exact (c i).add (g i)
  | mul _ _ ax ay =>
    obtain ⟨p,q,e,l,w,c⟩ := ax
    obtain ⟨r,s,a,b,m,g⟩ := ay
    refine ⟨p*r,q*s,by rw [eval_mul,e,a],natDegree_mul_le.trans (Nat.add_le_add l b),
      by rw [eval_mul];exact Nat.mul_le_mul w m,fun i => ?_⟩
    rw [coeff_mul,coeff_mul]
    exact Formula.sum _ _ _ (fun j _ => (c j.1).mul (g j.2))
  | weaken _ l k ih =>
    obtain ⟨p,q,e,n,w,c⟩ := ih
    exact ⟨p,q,e,n.trans l,w.trans k,fun i => (c i).weaken l le_rfl⟩

end AMC.Effective
