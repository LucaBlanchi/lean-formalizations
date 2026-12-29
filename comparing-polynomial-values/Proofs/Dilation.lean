module

public import Proofs.Initial
public import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Clear denominators of a finite rational inverse by changing the variable. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter

abbrev ratPoly (G : ℤ[X]) : ℚ[X] := G.map (Int.castRingHom ℚ)

lemma rat_inj : Function.Injective ratPoly := Polynomial.map_injective _ Int.cast_injective

lemma rat_coeff (G : ℤ[X]) (i : ℕ) : (ratPoly G).coeff i = G.coeff i := coeff_map _ _

lemma common_denom (Q : ℚ[X]) :
    ∃ D : ℕ, 0 < D ∧ ∃ P : ℤ[X], ratPoly P = C (D:ℚ)*Q := by
  let D := ∏ i ∈ Q.support, (Q.coeff i).den
  refine ⟨D,prod_pos (fun i _ => Rat.den_pos _),?_⟩
  change _ ∈ Set.range (Polynomial.map (Int.castRingHom ℚ))
  rw [←lifts_iff_set_range,lifts_iff_coeff_lifts]
  intro i
  rw [coeff_C_mul]
  by_cases e : Q.coeff i = 0
  · exact ⟨0,by simp [e]⟩
  have dvd : (Q.coeff i).den ∣ D :=
    dvd_prod_of_mem (fun j => (Q.coeff j).den) (mem_support_iff.mpr e)
  obtain ⟨m,hm⟩ := dvd
  refine ⟨m*(Q.coeff i).num,?_⟩
  simp only [Int.coe_castRingHom,hm,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  rw [mul_comm _ (m:ℚ),mul_assoc,Rat.den_mul_eq_num]

lemma rat_dilated (p : ℚ[X]) (q : ℚ) (i : ℕ) :
    (p.comp (C q * X)).coeff i = p.coeff i * q^i := by
  have e := p.as_sum_range_C_mul_X_pow' (show p.natDegree < p.natDegree+i+1 by omega)
  conv_lhs => rw [e]
  rw [Polynomial.sum_comp,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,← mul_assoc,← map_mul,
      coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j _ hj
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,←mul_assoc,←map_mul,
      coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]

lemma rational_jet (Q : ℚ[X]) (unit : Q.coeff 0 = 1) :
    ∃ (L : ℤ) (R : ℤ[X]), 0 < L ∧ R.coeff 0 = 1 ∧
      ratPoly (stretch R L) = (Q*X).comp (C (L:ℚ)*X) := by
  obtain ⟨D,hd,P,eq⟩ := common_denom Q
  have lift : Q.comp (C (D:ℚ)*X) ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [rat_dilated]
    cases i with
    | zero => exact ⟨1,by simp [unit]⟩
    | succ i =>
      refine ⟨P.coeff (i+1)*(D:ℤ)^i,?_⟩
      simp only [Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,Int.cast_natCast,←rat_coeff,eq,coeff_C_mul]
      rw [pow_succ];ring
  obtain ⟨R,hr⟩ := (lifts_iff_set_range _).mp lift
  change ratPoly R = _ at hr
  refine ⟨D,R,by exact_mod_cast hd,?_,?_⟩
  · apply Int.cast_injective (α:=ℚ)
    rw [←rat_coeff,hr,rat_dilated,unit];simp
  simp only [ratPoly,stretch,Polynomial.map_mul,map_C,map_X,Int.coe_castRingHom,Int.cast_natCast,
    mul_comp,X_comp]
  rw [show Polynomial.map _ R = _ from hr]
  ring

lemma lift_sign (F R : ℤ[X]) {Q : ℚ[X]} {L : ℤ} (hl : 0 < L)
    (eq : ratPoly (stretch R L) = (Q*X).comp (C (L:ℚ)*X)) (i : ℕ) :
    0 ≤ (F.comp (stretch R L)).coeff i ↔ 0 ≤ ((ratPoly F).comp (Q*X)).coeff i := by
  have hh : ratPoly (F.comp (stretch R L)) =
      ((ratPoly F).comp (Q*X)).comp (C (L:ℚ)*X) := by
    rw [comp_assoc,←eq]
    exact map_comp _ _ _
  rw [←mul_nonneg_iff_of_pos_right (pow_pos (show 0 < (L:ℚ) by exact_mod_cast hl) i),
    ←rat_dilated,←hh,rat_coeff]
  exact_mod_cast Iff.rfl

lemma substitute_jet {F G : ℤ[X]} {e m : ℕ} (h : Substitution F G) (ini : Initial G e)
    (hm : G.natDegree ≤ m) (Q : ℚ[X]) (unit : Q.coeff 0 = 1)
    (low : ∀ i < m+e, 0 ≤ ((ratPoly G).comp (Q*X)).coeff i) :
    ∀ i ≤ m, 0 ≤ ((ratPoly F).comp (Q*X)).coeff i := by
  obtain ⟨L,R,hl,hr,eq⟩ := rational_jet Q unit
  obtain ⟨V,hv,pos,keep⟩ := grow_complete ini hm hr hl
    (fun i hi => (lift_sign G R hl eq i).mpr (low i hi))
  intro i hi
  rw [←lift_sign F R hl eq i,←keep F i hi]
  exact h _ hv pos i

end PolyPowers
