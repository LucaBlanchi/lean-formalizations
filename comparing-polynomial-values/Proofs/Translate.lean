module

public import Proofs.Differential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Translate before applying the inverse test. The tests persist after
subtracting an arbitrary rational polynomial in G above its degree. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {F G : ℤ[X]} {U H : ℚ[X]} {j : ℕ}

lemma translate_coefficient (h : 0 < G.leadingCoeff) (n : ℕ) (hn : n ≤ G.natDegree) :
    ∀ᶠ c : ℕ in atTop, 0 < (G.comp (X+C (c:ℤ))).coeff n := by
  induction n generalizing G with
  | zero =>
    by_cases hz : 0 < G.natDegree
    · filter_upwards [grow_input hz h 0] with c hc
      simpa [coeff_zero_eq_eval_zero,eval_comp] using hc
    exact Eventually.of_forall fun c => by
      have hh : 0 < G.coeff 0 := by
        simpa [leadingCoeff,show G.natDegree = 0 by omega] using h
      conv_rhs => rw [eq_C_of_natDegree_eq_zero (by omega : G.natDegree = 0),C_comp,coeff_C_zero]
      exact hh
  | succ n ih =>
    have dh : 0 < (derivative G).leadingCoeff := by
      rw [leadingCoeff_derivative];exact mul_pos h (by omega)
    filter_upwards [ih dh (by rw [natDegree_derivative];omega)] with c hc
    have e := derivative_comp G (X+C (c:ℤ))
    rw [derivative_X_add_C,one_mul] at e
    rw [←e,coeff_derivative] at hc
    exact pos_of_mul_pos_left hc (by omega)

lemma translate_initial (h : Growth G) :
    ∀ᶠ c : ℕ in atTop, Initial (G.comp (X+C (c:ℤ))) 1 := by
  have hh : ∀ᶠ c : ℕ in atTop, ∀ n ∈ Set.Iic G.natDegree,
      0 < (G.comp (X+C (c:ℤ))).coeff n :=
    (eventually_all_finite (Set.finite_Iic _)).mpr (fun i hi => translate_coefficient h.2 i hi)
  filter_upwards [hh] with c hc
  refine ⟨fun i => ?_,by decide,hc 1 h.1,fun i hi he => by omega⟩
  rcases le_or_gt i G.natDegree with l|l
  · exact (hc _ l).le
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp,natDegree_X_add_C,mul_one];exact l)]

lemma translate_test (h : Substitution F G) (c : ℤ) :
    Substitution (F.comp (X+C c)) (G.comp (X+C c)) := by
  intro W hw pos
  rw [comp_assoc] at pos ⊢
  exact h _ (Growth.comp ⟨by rw [natDegree_X_add_C];decide,
    by rw [leadingCoeff_X_add_C];decide⟩ hw) pos

lemma rational_translation (G : ℤ[X]) (Q : ℚ[X]) (c : ℕ) :
    (ratPoly (G.comp (X+C (c:ℤ)))).comp (Q*X) = (ratPoly G).comp (Q*X+C (c:ℚ)) := by
  simp only [ratPoly,map_comp,Polynomial.map_add,map_C,map_X,Int.coe_castRingHom,
    Int.cast_natCast,comp_assoc,add_comp,X_comp,C_comp]

lemma residual_test (h : Substitution F G) (hg : Growth G)
    (hu : ratPoly F = H.comp (ratPoly G) + U) (hj : H.natDegree < j) :
    ∀ᶠ c : ℕ in atTop, 0 ≤ (dnum (ratPoly G) U j).eval (c:ℚ) := by
  filter_upwards [translate_initial hg] with c init
  let G' := G.comp (X+C (c:ℤ))
  let a := (ratPoly G).eval (c:ℚ)
  let b := (G'.coeff 1:ℚ)
  have bp : 0 < b := by unfold b G'; exact_mod_cast init.2.2.1
  obtain ⟨Q,_,dv,hp⟩ := inverse_test init (translate_test h c) (j+1)
  have e0 : ((G'.coeff 0):ℚ) = a := by
    rw [←rat_coeff,coeff_zero_eq_eval_zero]
    simp [ratPoly,G',map_comp,eval_comp,a]
  have ef : headForm G' 1 = C a+C b*X := by rw [headForm,e0,pow_one]
  let W := Q*X+C (c:ℚ)
  have ev : W.eval 0 = c := by simp [W]
  have dvd : X^(j+2) ∣ (ratPoly G).comp W-(C a+C b*X) := by
    rw [←ef,←rational_translation];exact dv
  have hd : (H.comp (C a+C b*X)).natDegree < j := by
    rw [natDegree_comp]
    have le : (C a+C b*X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by rw [natDegree_C_mul_X _ bp.ne',natDegree_C];decide)
    exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left H.natDegree le) hj
  have ht := X_pow_dvd_iff.mp (comp_dvd H dvd) j (by omega)
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt hd,sub_zero] at ht
  have p := hp j (by omega)
  rw [rational_translation,hu,add_comp,comp_assoc,coeff_add] at p
  apply jet_sign U bp ev dvd
  exact (by rw [ht,zero_add] at p;exact p)

lemma leading_sign (h : ∀ᶠ c : ℕ in atTop, 0 ≤ U.eval (c:ℚ)) : 0 ≤ U.leadingCoeff := by
  by_contra! neg
  obtain ⟨D,d,P,hp⟩ := common_denom (-U)
  have lc : 0 < P.leadingCoeff := by
    have hh := congrArg Polynomial.leadingCoeff hp
    rw [show (ratPoly P).leadingCoeff = _ from leadingCoeff_map_of_injective
      (f:=Int.castRingHom ℚ) Int.cast_injective P,leadingCoeff_mul,leadingCoeff_C,
      leadingCoeff_neg,Int.coe_castRingHom] at hh
    change (P.leadingCoeff:ℚ) = _ at hh
    have : 0 < (P.leadingCoeff:ℚ) := by rw [hh];exact mul_pos (by positivity) (neg_pos.mpr neg)
    exact_mod_cast this
  obtain ⟨c,hc,pc⟩ := (h.and (translate_coefficient lc 0 (Nat.zero_le _))).exists
  have pos : 0 < (ratPoly P).eval (c:ℚ) := by
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add] at pc
    have e := eval_map_apply (p:=P) (Int.castRingHom ℚ) (c:ℤ)
    simp only [Int.coe_castRingHom,Int.cast_natCast] at e
    rw [show (ratPoly P).eval _ = _ from e]
    exact_mod_cast pc
  rw [hp,eval_mul,eval_C,eval_neg] at pos
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hc))) pos

end PolyPowers
