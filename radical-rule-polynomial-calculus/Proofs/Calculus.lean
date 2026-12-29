module
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RadicalPC
open MvPolynomial
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {r : Bool} {D : ℕ} {P Q : MvPolynomial σ K}

/-- Degree-bounded polynomial calculus. The flag enables the radical inference. -/
inductive Derives (F : Set (MvPolynomial σ K)) (r : Bool) (D : ℕ) :
    MvPolynomial σ K → Prop where
  | input {P : MvPolynomial σ K} : P ∈ F → P.totalDegree ≤ D → Derives F r D P
  | zero : Derives F r D 0
  | add {P Q : MvPolynomial σ K} : Derives F r D P → Derives F r D Q → Derives F r D (P + Q)
  | scale {P : MvPolynomial σ K} (c : K) : Derives F r D P → Derives F r D (c • P)
  | var {P : MvPolynomial σ K} (i : σ) : Derives F r D P → (P * X i).totalDegree ≤ D → Derives F r D (P * X i)
  | root {P : MvPolynomial σ K} : r = true → Derives F r D (P^2) → Derives F r D P

def Boolean (F : Set (MvPolynomial σ K)) := ∀ i, X i ^ 2 - X i ∈ F

theorem deg_square (P : MvPolynomial σ K) : (P ^ 2).totalDegree = 2 * P.totalDegree := by
  by_cases h : P = 0
  · simp [h]
  rw [sq,totalDegree_mul_of_isDomain h h,two_mul]

theorem Derives.degree (h : Derives F r D P) : P.totalDegree ≤ D := by
  induction h with
  | input _ d | var _ _ d => exact d
  | zero => simp
  | add _ _ h g => exact (totalDegree_add ..).trans (max_le h g)
  | scale _ _ h => exact (totalDegree_smul_le ..).trans h
  | root _ _ h => rw [deg_square] at h; omega

theorem Derives.sub (h : Derives F r D P) (g : Derives F r D Q) : Derives F r D (P-Q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.scale (-1))

theorem Derives.sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K)
    (h : ∀ i ∈ s, Derives F r D (f i)) : Derives F r D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Derives.zero (F := F) (D := D) (r := r))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem degree_le {P Q : MvPolynomial σ K} (h : P.support ⊆ Q.support) :
    P.totalDegree ≤ Q.totalDegree := by
  rw [totalDegree_eq,totalDegree_eq]
  exact Finset.sup_mono h

theorem split_degree {a : σ →₀ ℕ} {b : K} (ha : a ∉ P.coeff.support) (hb : b ≠ 0) :
    max (monomial a b).totalDegree P.totalDegree ≤ (monomial a b + P).totalDegree := by
  classical
  change a ∉ P.support at ha
  have he : P.coeff a = 0 := not_not.mp (mt mem_support_iff.mpr ha)
  apply max_le <;> apply degree_le <;> intro i hi
  · simp [support_monomial,hb] at hi
    subst i; simp [mem_support_iff,he,hb]
  · have ne : a ≠ i := fun e => ha (e.symm ▸ hi)
    simpa [mem_support_iff,coeff_monomial,ne] using (mem_support_iff.mp hi)

theorem Derives.times (h : Derives F r D P) (Q : MvPolynomial σ K)
    (d : P.totalDegree + Q.totalDegree ≤ D) : Derives F r D (P * Q) := by
  induction Q using MvPolynomial.induction_on'' with
  | C a => rw [mul_comm,C_mul']; exact h.scale a
  | monomial_add a b f ha hb ih im =>
    have e := split_degree ha hb
    rw [mul_add]
    exact (im (by omega)).add (ih (by omega))
  | mul_X f i ih =>
    by_cases hf : f = 0
    · simp [hf]; exact .zero
    rw [totalDegree_mul_of_isDomain hf (X_ne_zero i),totalDegree_X] at d
    rw [← mul_assoc]
    exact (ih (by omega)).var i ((totalDegree_mul ..).trans
      ((Nat.add_le_add (totalDegree_mul ..) (totalDegree_X _).le).trans (by omega)))

end RadicalPC
