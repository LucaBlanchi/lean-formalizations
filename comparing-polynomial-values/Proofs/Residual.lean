module

public import Proofs.Translate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separate off the part with leading exponent outside the degree semigroup.
Such a remainder has derivatives of alternating sign at infinity. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter

variable {F G U : ℚ[X]} {j : ℕ}

lemma decompose (F : ℚ[X]) (hg : 0 < G.natDegree) :
    ∃ H R : ℚ[X], F = H.comp G + R ∧ (R = 0 ∨ ¬G.natDegree ∣ R.natDegree) := by
  induction en : F.natDegree using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases z : n = 0
    · exact ⟨C (F.coeff 0),0,by rw [C_comp,add_zero];exact eq_C_of_natDegree_eq_zero (by omega),.inl rfl⟩
    by_cases dvd : G.natDegree ∣ F.natDegree
    · obtain ⟨k,hk⟩ := dvd
      have hf : F ≠ 0 := by intro h;rw [h,natDegree_zero] at en;omega
      have gn : G ≠ 0 := by intro h;rw [h,natDegree_zero] at hg;omega
      let a := F.leadingCoeff/G.leadingCoeff^k
      have an : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hf)
        (pow_ne_zero _ (leadingCoeff_ne_zero.mpr gn))
      let V := C a*X^k
      have e : V.comp G = C a*G^k := by simp [V]
      have d : (V.comp G).natDegree = F.natDegree := by rw [e,natDegree_C_mul an,natDegree_pow,hk,mul_comm]
      have eq : (V.comp G).leadingCoeff = F.leadingCoeff := by
        rw [e,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow]
        exact div_mul_cancel₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr gn))
      have lt : (F-V.comp G).natDegree < F.natDegree := by
        have le := natDegree_sub_le F (V.comp G)
        rw [d,max_self] at le
        refine lt_of_le_of_ne le ?_
        intro h
        have hc : (F-V.comp G).coeff F.natDegree = 0 := by
          rw [coeff_sub, (congrArg (V.comp G).coeff d.symm).trans eq]
          exact sub_self _
        rw [←h] at hc
        have hz := leadingCoeff_eq_zero.mp hc
        rw [hz,natDegree_zero] at h
        omega
      obtain ⟨H,R,he,hr⟩ := ih _ (by omega : (F-V.comp G).natDegree < n) _ rfl
      refine ⟨H+V,R,?_,hr⟩
      rw [add_comp]
      linear_combination he
    exact ⟨0,F,by simp,.inr dvd⟩

lemma product_coefficient {P Q : ℚ[X]} (pn : P ≠ 0) (qn : Q ≠ 0) {n : ℕ}
    (deg : P.natDegree + Q.natDegree = n) :
    (P*Q).coeff n = P.leadingCoeff*Q.leadingCoeff := by
  rw [←deg,←natDegree_mul pn qn]
  rw [←leadingCoeff,leadingCoeff_mul]

set_option maxHeartbeats 600000 in
lemma dnum_step (gd : 2 ≤ G.natDegree) (ud : 0 < U.natDegree)
    (cur : (dnum G U j).natDegree = U.natDegree + j*(G.natDegree-2)) :
    let n := U.natDegree + (j+1)*(G.natDegree-2)
    (dnum G U (j+1)).natDegree ≤ n ∧
    (dnum G U (j+1)).coeff n = (dnum G U j).leadingCoeff * (derivative G).leadingCoeff *
      ((U.natDegree:ℚ)-j*G.natDegree) := by
  let V := dnum G U j
  let P := derivative G
  let n := U.natDegree + (j+1)*(G.natDegree-2)
  have pd : P.natDegree = G.natDegree-1 := natDegree_derivative _
  have vd : V.natDegree = U.natDegree + j*(G.natDegree-2) := cur
  have vn : V ≠ 0 := by intro h;rw [h,natDegree_zero] at vd;omega
  have pn : P ≠ 0 := by intro h;rw [h,natDegree_zero] at pd;omega
  have nd : derivative V ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [leadingCoeff_derivative]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr vn) (by exact_mod_cast show V.natDegree ≠ 0 by omega)
  have np : derivative P ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [leadingCoeff_derivative]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr pn) (by exact_mod_cast show P.natDegree ≠ 0 by omega)
  have d₁ : (derivative V).natDegree + P.natDegree = n := by
    rw [natDegree_derivative]
    unfold n
    rw [Nat.succ_mul]
    omega
  have d₂ : V.natDegree + (derivative P).natDegree = n := by
    rw [natDegree_derivative]
    unfold n
    rw [Nat.succ_mul]
    omega
  change (derivative V*P - C ((2*j:ℕ):ℚ)*(V * derivative P)).natDegree ≤ n ∧
    (derivative V*P - C ((2*j:ℕ):ℚ)*(V * derivative P)).coeff n =
    V.leadingCoeff * P.leadingCoeff * _
  refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans d₁.le)
    ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans d₂.le))),?_⟩
  rw [coeff_sub,coeff_C_mul,product_coefficient nd pn d₁,product_coefficient vn np d₂,
    leadingCoeff_derivative V,leadingCoeff_derivative P,vd,pd]
  push_cast [Nat.cast_sub (show 2 ≤ G.natDegree by omega),Nat.cast_sub (show 1 ≤ G.natDegree by omega)]
  ring

lemma dnum_degrees (h : ¬G.natDegree ∣ U.natDegree) (hg : 0 < G.natDegree) (j : ℕ) :
    (dnum G U j).natDegree = U.natDegree + j*(G.natDegree-2) ∧
    (dnum G U j).leadingCoeff ≠ 0 := by
  have gd : 2 ≤ G.natDegree := by
    by_contra! hlt;exact h (by rw [show G.natDegree = 1 by omega];exact one_dvd _)
  have ud : 0 < U.natDegree := by by_contra! l;exact h (by rw [show U.natDegree = 0 by omega];simp)
  induction j with
  | zero =>
    simp only [dnum,zero_mul,add_zero,true_and]
    exact leadingCoeff_ne_zero.mpr (by intro h;rw [h,natDegree_zero] at ud;omega)
  | succ j ih =>
    obtain ⟨bound,eq⟩ := dnum_step gd ud ih.1
    have ne : (derivative G).leadingCoeff ≠ 0 := by
      apply leadingCoeff_ne_zero.mpr
      intro e
      have := natDegree_derivative G
      rw [e,natDegree_zero] at this
      omega
    have neq : (U.natDegree:ℚ)-j*G.natDegree ≠ 0 := by
      intro hq
      have eq : U.natDegree = j*G.natDegree := by exact_mod_cast sub_eq_zero.mp hq
      exact h ⟨j,eq.trans (mul_comm _ _)⟩
    have nn := ne_of_eq_of_ne eq (mul_ne_zero (mul_ne_zero ih.2 ne) neq)
    have deg := natDegree_eq_of_le_of_coeff_ne_zero bound nn
    exact ⟨deg,by rw [leadingCoeff,deg];exact nn⟩

end PolyPowers
