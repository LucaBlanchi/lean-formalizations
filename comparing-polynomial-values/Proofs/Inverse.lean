module

public import Proofs.Dilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Formal inversion to finite order, also at a multiple zero. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter

variable {Q : ℚ[X]} {m e l : ℕ} {G F : ℤ[X]}

lemma perturb_power (unit : Q.coeff 0 = 1) (hm : 0 < m) (a : ℚ) (j : ℕ) :
    ∃ V : ℚ[X], (Q+C a*X^m)^j-Q^j = C a*V*X^m ∧ V.coeff 0 = j := by
  induction j with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨V,hV,e⟩ := ih
    refine ⟨(Q+C a*X^m)^j+V*Q,?_,?_⟩
    · rw [pow_succ,pow_succ]
      linear_combination Q*hV
    rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_pow,eval_add,eval_mul,
      eval_pow,eval_X,zero_pow hm.ne',mul_zero,add_zero,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,unit,e]
    simp [add_comm]

lemma perturb_term (unit : Q.coeff 0 = 1) (hm : 0 < m) (a : ℚ) (j : ℕ) (hl : l ≤ m+j) :
    ((((Q+C a*X^m)*X)^j).coeff l)-(((Q*X)^j).coeff l) =
      if l = m+j then a*j else 0 := by
  obtain ⟨V,hV,e⟩ := perturb_power unit hm a j
  rw [←coeff_sub,mul_pow,mul_pow,←sub_mul,hV,mul_assoc _ (X^m),←pow_add,coeff_mul_X_pow']
  split
  · have eq : l = m+j := by omega
    rw [eq,Nat.sub_self,coeff_C_mul,e,ite_eq_left rfl]
  rw [ite_eq_right (by omega)]

lemma perturb_outer (ini : Initial G e) (unit : Q.coeff 0 = 1)
    (hm : 0 < m) (a : ℚ) (hl : l ≤ m+e) :
    ((ratPoly G).comp ((Q+C a*X^m)*X)).coeff l - ((ratPoly G).comp (Q*X)).coeff l =
      if l = m+e then (G.coeff e:ℚ) * (a*e) else 0 := by
  rw [comp_coeff,comp_coeff,←sum_sub_distrib]
  have hi : e < (ratPoly G).natDegree+1 := by
    by_contra! h
    have := coeff_eq_zero_of_natDegree_lt (show (ratPoly G).natDegree < e by omega)
    rw [rat_coeff] at this
    exact ini.2.2.1.ne' (by exact_mod_cast this)
  rw [sum_eq_single_of_mem e (mem_range.mpr hi)]
  · rw [←mul_sub,perturb_term unit hm a e hl,rat_coeff]
    split <;> simp
  intro j _ hj
  rw [←mul_sub,rat_coeff]
  by_cases z : j = 0
  · simp [z]
  rcases lt_or_ge j e with b|b
  · rw [ini.2.2.2 j (by omega) b,Int.cast_zero,zero_mul]
  rw [perturb_term unit hm a j (by omega),ite_eq_right (by omega),mul_zero]

def headForm (G : ℤ[X]) (e : ℕ) : ℚ[X] :=
  C (G.coeff 0:ℚ) + C (G.coeff e:ℚ)*X^e

lemma inverse_jet (ini : Initial G e) (m : ℕ) (hm : 1 ≤ m) :
    ∃ Q : ℚ[X], Q.coeff 0 = 1 ∧ X^(m+e) ∣ (ratPoly G).comp (Q*X) - headForm G e := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨1,by simp,X_pow_dvd_iff.mpr fun i hi => ?_⟩
    rw [one_mul,comp_X,coeff_sub,rat_coeff,headForm,coeff_add,coeff_C,coeff_C_mul_X_pow]
    have ep := ini.2.1
    split_ifs with h h' h'' <;> try omega
    · subst i;ring
    · subst i;ring
    rw [ini.2.2.2 i (by omega) (by omega)]
    simp
  | succ m hm ih =>
    obtain ⟨Q,hQ,dv⟩ := ih
    let a := ((headForm G e).coeff (m+e)-((ratPoly G).comp (Q*X)).coeff (m+e)) /
      ((G.coeff e:ℚ)*e)
    refine ⟨Q+C a*X^m,?_,X_pow_dvd_iff.mpr fun i hi => ?_⟩
    · rw [coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega),add_zero,hQ]
    have h := perturb_outer ini hQ hm a (show i ≤ m+e by omega)
    rw [coeff_sub]
    by_cases eq : i = m+e
    · subst i
      rw [ite_eq_left rfl] at h
      have ep : 0 < e := ini.2.1
      have pos : 0 < (G.coeff e:ℚ) := by exact_mod_cast ini.2.2.1
      have ev := div_mul_cancel₀ ((headForm G e).coeff (m+e)-((ratPoly G).comp (Q*X)).coeff (m+e))
        (by positivity : (G.coeff e:ℚ)*e ≠ 0)
      unfold a at h
      linarith
    have z := X_pow_dvd_iff.mp dv i (by omega)
    rw [coeff_sub] at z
    rw [ite_eq_right eq] at h
    linarith

lemma inverse_test (ini : Initial G e) (sub : Substitution F G) (m : ℕ) :
    ∃ Q : ℚ[X], Q.coeff 0 = 1 ∧ X^(m+e) ∣ (ratPoly G).comp (Q*X) - headForm G e ∧
        ∀ i ≤ m, 0 ≤ ((ratPoly F).comp (Q*X)).coeff i := by
  let k := m + G.natDegree + 1
  obtain ⟨Q,unit,dv⟩ := inverse_jet ini k (by unfold k;omega)
  have ex := substitute_jet sub ini (by unfold k;omega : G.natDegree ≤ k) Q unit
  have pos (i : ℕ) (hi : i < k+e) : 0 ≤ ((ratPoly G).comp (Q*X)).coeff i := by
    have h := X_pow_dvd_iff.mp dv i hi
    rw [coeff_sub] at h
    rw [sub_eq_zero.mp h,headForm,coeff_add,coeff_C,coeff_C_mul_X_pow]
    have : 0 ≤ (G.coeff 0:ℚ) := by exact_mod_cast ini.1 0
    have : 0 ≤ (G.coeff e:ℚ) := by exact_mod_cast ini.1 e
    split_ifs <;> positivity
  exact ⟨Q,unit,dvd_trans (pow_dvd_pow _ (show m+e ≤ k+e by unfold k;omega)) dv,
    fun i hi => ex pos i (by unfold k;omega)⟩

end PolyPowers
