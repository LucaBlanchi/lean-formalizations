module

public import AiMath.LittlewoodCompanionBlocks
public import AiMath.LittlewoodProductPrefix
public import OdlyzkoPoonen.Probability.AverageBounds

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- At fixed first lift, the e low coefficients give exactly e independent
fair upper bits. This is a bijection of the entire second lift-word space. -/
theorem lowCompanionBits_injective {d e : ℕ} (a U : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (ha : a ⟨0,hd⟩=true) : Function.Injective (lowCompanionBits a U b) := by
  intro V W h
  have hunit : IsUnit ((liftPolynomial a U).coeff 0) := by
    rw [liftPolynomial_coeff_low a U 0 hd,ha]
    exact odd_lift_coefficient_isUnit _
  have hprod : ∀ j ≤ e, (rawLiftCompanion a U b V).coeff j=(rawLiftCompanion a U b W).coeff j := by
    intro j hj
    by_cases hj0 : j=0
    · subst j
      simp only [rawLiftCompanion,mul_coeff_zero,reflected_lift_coeff_zero,mul_one]
    · apply residue_four_determined
      · exact (rawLiftCompanion_coeff_reduction a U b V j).trans
          (rawLiftCompanion_coeff_reduction a U b W j).symm
      · have hh := congrFun h ⟨j-1,by omega⟩
        simpa only [lowCompanionBits,Nat.sub_add_cancel (by omega : 1≤j)] using hh
  have hc := product_prefix_cancel (liftPolynomial a U)
    (reflect e (liftPolynomial b V)) (reflect e (liftPolynomial b W)) hunit e hprod
  funext i
  apply liftCoefficient_injective (b i)
  have hh := hc (e-i.val) (by omega)
  rw [coeff_reflect,coeff_reflect,revAt_le (by omega : e-i.val≤e),
    Nat.sub_sub_self (Nat.le_of_lt i.isLt)] at hh
  simpa only [liftPolynomial_coeff_low _ _ _ i.isLt] using hh

theorem lowCompanionBits_bijective {d e : ℕ} (a U : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (ha : a ⟨0,hd⟩=true) : Function.Bijective (lowCompanionBits a U b) := by
  have hi := lowCompanionBits_injective a U b hd ha
  exact ⟨hi,Finite.surjective_of_injective hi⟩

/-- At fixed second lift, the d high coefficients give d independent fair
upper bits. No joint independence of the low and high blocks is asserted. -/
theorem highCompanionBits_bijective {d e : ℕ} (a : Fin d → Bool) (b V : Fin e → Bool)
    (he : 0<e) (hb : b ⟨0,he⟩=true) :
    Function.Bijective (fun U : Fin d → Bool => highCompanionBits a U b V) := by
  exact lowCompanionBits_bijective b V a he hb

/-- Marginal low-block law on the actual, unrestricted product space of
both lift words. Conditional bijections imply this equality for every test. -/
theorem lowCompanionBits_uniformAverage {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (ha : a ⟨0,hd⟩=true) (f : (Fin e → Bool) → ℝ) :
    uniformAverage (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      f (lowCompanionBits a w.1 b w.2)) = uniformAverage f := by
  rw [uniformAverage_product (fun U V => f (lowCompanionBits a U b V))]
  have heq : (fun U : Fin d → Bool => uniformAverage (fun V => f (lowCompanionBits a U b V))) =
      (fun _ : Fin d → Bool => uniformAverage f) := by
    funext U
    exact uniformAverage_bijective (lowCompanionBits_bijective a U b hd ha) f
  rw [heq,uniformAverage_const]

theorem highCompanionBits_uniformAverage {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (he : 0<e) (hb : b ⟨0,he⟩=true) (f : (Fin d → Bool) → ℝ) :
    uniformAverage (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      f (highCompanionBits a w.1 b w.2)) = uniformAverage f := by
  change uniformAverage (fun w : (Fin d → Bool) × (Fin e → Bool) =>
    f (lowCompanionBits b w.2 a w.1)) = uniformAverage f
  calc
    _ = uniformAverage (fun w : (Fin e → Bool) × (Fin d → Bool) =>
        f (lowCompanionBits b w.1 a w.2)) :=
      uniformAverage_equiv (Equiv.prodComm _ _) _
    _ = _ := lowCompanionBits_uniformAverage b a he hb f

theorem lowCompanionBits_uniformProbability {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (ha : a ⟨0,hd⟩=true) (E : (Fin e → Bool) → Prop) :
    uniformProbability (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      E (lowCompanionBits a w.1 b w.2)) = uniformProbability E := by
  rw [uniformProbability_eq_average_indicator,uniformProbability_eq_average_indicator]
  exact lowCompanionBits_uniformAverage a b hd ha (fun v => if E v then 1 else 0)

theorem highCompanionBits_uniformProbability {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (he : 0<e) (hb : b ⟨0,he⟩=true) (E : (Fin d → Bool) → Prop) :
    uniformProbability (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      E (highCompanionBits a w.1 b w.2)) = uniformProbability E := by
  rw [uniformProbability_eq_average_indicator,uniformProbability_eq_average_indicator]
  exact highCompanionBits_uniformAverage a b he hb (fun v => if E v then 1 else 0)

#print axioms lowCompanionBits_bijective
#print axioms highCompanionBits_uniformProbability
end AiMath.Littlewood
