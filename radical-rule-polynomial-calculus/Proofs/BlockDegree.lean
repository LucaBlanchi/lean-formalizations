module
public import Proofs.Substitution
public import Mathlib.Algebra.MvPolynomial.Expand
@[expose] public section
noncomputable section
namespace RadicalPC.Substitution
open Finset MvPolynomial
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
variable {D w : ℕ}
local notation "Vec₁" => Vec (J × T) K
local notation "Seq₁" => ℕ → Vec (J × T) K
variable {M : Type} [DecidableEq M] [Fintype M]
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ
local notation "Y" => MvPolynomial M K

def substBlocks (J T : Type) [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
    (a : M → K) : Y →ₐ[K] MvPolynomial (M × J × T) K :=
  aeval (fun i => C (a i) + blockSum K J T i)

omit [DecidableEq M] [Fintype M] in
theorem subst_X (a : M → K) (i : M) :
    substBlocks J T a (X i) = (C (a i) + blockSum K J T i : R) :=
  aeval_X _ _

theorem degree_map {U V : Type} (f : MvPolynomial U K →ₐ[K] MvPolynomial V K)
    {k : ℕ} (h : ∀ i, (f (X i)).totalDegree ≤ k) (P : MvPolynomial U K) :
    (f P).totalDegree ≤ P.totalDegree*k := by
  induction P using MvPolynomial.induction_on'' with
  | C c =>
    have e : f (C c) = C c := f.commutes c
    simp [e]
  | monomial_add a b P ha hb ih im =>
    rw [map_add]
    refine (totalDegree_add ..).trans ?_
    have e := split_degree ha hb
    exact max_le (im.trans (Nat.mul_le_mul_right _ ((le_max_left _ _).trans e)))
      (ih.trans (Nat.mul_le_mul_right _ ((le_max_right _ _).trans e)))
  | mul_X P i ih =>
    by_cases hz : P = 0
    · simp [hz]
    rw [map_mul,totalDegree_mul_of_isDomain hz (X_ne_zero i),totalDegree_X,Nat.succ_mul]
    exact (totalDegree_mul ..).trans (Nat.add_le_add ih (h i))

omit [Fintype M] in
theorem subst_le (a : M → K) (P : Y) :
    (substBlocks J T a P).totalDegree ≤ P.totalDegree*t := by
  apply degree_map
  intro i
  rw [subst_X]
  exact (totalDegree_add ..).trans (max_le (by simp) (block_bound _))

def collapse (j : J) : MvPolynomial (M × J × T) K →ₐ[K] Y :=
  aeval (fun z => if z.2.1 = j then X z.1 else 0)

omit [Fintype J] [Fintype M] in
theorem map_single_row {U : Type} (f : M × J × T → MvPolynomial U K) (i : M) (j : J) :
    aeval f (monomial (rowExp T i j) (1:K)) = ∏ k, f (i,j,k) := by
  rw [aeval_monomial,map_one,one_mul,Finsupp.prod,row_support,prod_product,prod_singleton,
    row,prod_product,prod_singleton]
  apply prod_congr rfl
  intro k _
  simp [rowExp,Finsupp.indicator_apply]

omit [Fintype M] in
theorem collapse_block (a : M → K) (j : J) (ht : 0 < t) (i : M) :
    collapse j (substBlocks J T a (X i)) = C (a i) + X i ^ t := by
  rw [subst_X,map_add,show collapse j (C (a i)) = (C (a i) : Y) from (collapse j).commutes _]
  congr 1
  unfold collapse blockSum
  rw [map_sum,sum_eq_single_of_mem j (mem_univ _)]
  · rw [map_single_row]
    simp
  intro b _ h
  rw [map_single_row]
  simp [h,zero_pow ht.ne']

omit [Fintype M] in
theorem exact_degree (a : M → K) (j : J) (ht : 0 < t) (P : Y) :
    (substBlocks J T a P).totalDegree = P.totalDegree*t := by
  refine le_antisymm (subst_le a P) ?_
  let f : Y →ₐ[K] Y := aeval (fun i => C (a i)+X i)
  let g : Y →ₐ[K] Y := aeval (fun i => X i-C (a i))
  have gf : g.comp f = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [g,f,algebraMap_eq]
  have low : P.totalDegree ≤ (f P).totalDegree := by
    have e := degree_map g (k := 1) (fun i => by
      unfold g;rw [aeval_X];exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le) (f P)
    rw [← AlgHom.comp_apply,gf,Nat.mul_one] at e
    exact e
  have h : (collapse (T := T) j).comp (substBlocks J T a) = (expand t).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,collapse_block _ _ ht,AlgHom.comp_apply]
    simp [f,algebraMap_eq]
  have e := degree_map (collapse (T := T) (K := K) (M := M) j) (k := 1)
    (fun z => by unfold collapse;rw [aeval_X];split <;> simp) (substBlocks J T a P)
  rw [← AlgHom.comp_apply,h,AlgHom.comp_apply,totalDegree_expand,Nat.mul_one] at e
  exact (Nat.mul_le_mul_right _ low).trans e

end RadicalPC.Substitution
