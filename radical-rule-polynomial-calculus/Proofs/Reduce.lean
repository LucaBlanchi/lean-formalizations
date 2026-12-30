module
public import Proofs.Frob
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.LinearAlgebra.Basis.VectorSpace
@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset
variable {σ K : Type} [Field K]
local notation "R" => MvPolynomial σ K

def flatExp (s : Finset σ) : σ →₀ ℕ :=
  Finsupp.indicator s fun _ _ => 1

@[simp] theorem flat_support (s : Finset σ) : (flatExp s).support = s := by
  classical
  ext i
  simp [flatExp,Finsupp.mem_support_iff,Finsupp.indicator_apply]

theorem flat_prod (s : Finset σ) (c : K) :
    monomial (flatExp s) c = c • (∏ i ∈ s, X i : R) := by
  classical
  rw [monomial_eq,smul_eq_C_mul,Finsupp.prod,flat_support]
  congr 1
  apply prod_congr rfl
  intro i hi
  simp [flatExp,Finsupp.indicator_apply,hi]

def ml : R →ₗ[K] R :=
  (basisMonomials _ K).constr K fun e => monomial (flatExp e.support) 1

theorem ml_mono (e : σ →₀ ℕ) (c : K) :
    ml (monomial e c) = monomial (flatExp e.support) c := by
  have eq : monomial e c = c • (basisMonomials _ K) e := by
    rw [coe_basisMonomials,smul_monomial,smul_eq_mul,mul_one]
  rw [eq,map_smul,ml,Module.Basis.constr_basis,smul_monomial,smul_eq_mul,mul_one]

@[simp] theorem ml_C (c : K) : ml (C c : R) = C c := by
  change ml (monomial 0 c : R) = monomial 0 c
  rw [ml_mono,flat_prod]; simp [smul_eq_C_mul]

@[simp] theorem ml_one : ml (1 : R) = 1 := by simpa using (ml_C (σ := σ) (1 : K))

theorem ml_degree_vars (P : R) : (ml P).totalDegree ≤ P.vars.card := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [ml_mono,flat_prod]
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  simp only [totalDegree_X,sum_const,smul_eq_mul,mul_one]
  exact card_le_card fun i hi => (mem_vars_iff_mem_support i).mpr ⟨e,he,hi⟩

theorem ml_mono_X [DecidableEq σ] (e : σ →₀ ℕ) (c : K) (i : σ) :
    ml (monomial e c * X i) = monomial (flatExp (insert i e.support)) c := by
  change ml (monomial e c * monomial (Finsupp.single i 1) 1) = _
  rw [monomial_mul_monomial,ml_mono,mul_one]
  have h : (e + Finsupp.single i 1).support = insert i e.support := by
    ext x; by_cases hx : x = i <;> simp [hx,Finsupp.mem_support_iff]
  rw [h]

theorem ml_mul_X (P : R) (i : σ) :
    ml (ml P * X i) = ml (P * X i) := by
  classical
  rw [P.as_sum,map_sum,sum_mul,map_sum,sum_mul,map_sum]
  apply sum_congr rfl
  intro e _
  rw [ml_mono,ml_mono_X,flat_support,ml_mono_X]

theorem ml_degree (P : R) : (ml P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [ml_mono,flat_prod]
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (le_totalDegree he)
  rw [Finsupp.sum]
  exact sum_le_sum fun i hi => by
    rw [totalDegree_X]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

variable {F : Set (MvPolynomial σ K)} {D : ℕ}

theorem ml_step (hf : Boolean F) (P : R) (i : σ) (hd : P.totalDegree + 1 ≤ D) :
    Derives F false D (ml P * X i - ml (P * X i)) := by
  classical
  conv in ml P * X i - _ => rw [P.as_sum,map_sum,sum_mul,sum_mul,map_sum,← sum_sub_distrib]
  apply Derives.sum
  intro e he
  rw [ml_mono,ml_mono_X,flat_prod,flat_prod,smul_mul_assoc,← smul_sub]
  apply Derives.scale
  by_cases hi : i ∈ e.support
  · rw [insert_eq_of_mem hi,← mul_prod_erase _ X hi]
    have bound : e.support.card ≤ P.totalDegree := by
      apply le_trans _ (le_totalDegree he)
      rw [Finsupp.sum]
      simpa using sum_le_sum (s := e.support) (f := fun _ => 1) (g := fun j => e j)
        (fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
    have hcard := card_erase_add_one hi
    have d := bool_degree (K := K) i 2 (by decide)
    have b : Derives F false D (X i ^ 2 - X i) := .input (hf i) (by omega)
    have dp : (∏ j ∈ e.support.erase i, (X j : R)).totalDegree ≤ (e.support.erase i).card := by
      simpa using totalDegree_finsetProd (e.support.erase i) (fun j => (X j : R))
    convert b.times (∏ j ∈ e.support.erase i, X j) (by omega) using 1
    ring
  · rw [prod_insert hi,mul_comm,sub_self]; exact .zero

theorem ml_diff (hf : Boolean F) (P : R) (hd : P.totalDegree ≤ D) :
    Derives F false D (P - ml P) := by
  induction P using MvPolynomial.induction_on'' with
  | C a => rw [ml_C,sub_self]; exact .zero
  | monomial_add a b f ha hb ih im =>
    obtain ⟨hl,hr⟩ := max_le_iff.mp (split_degree ha hb)
    rw [map_add,add_sub_add_comm]
    exact (im (hl.trans hd)).add (ih (hr.trans hd))
  | mul_X P i ih =>
    by_cases hz : P = 0
    · simp [hz]; exact .zero
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X] at hd
    have dp := (totalDegree_sub P (ml P)).trans (max_le le_rfl (ml_degree P))
    have e := (ih (by omega)).var i ((totalDegree_mul ..).trans (by rw [totalDegree_X]; omega))
    convert e.add (ml_step hf P i hd) using 1
    ring

end RadicalPC.Size
