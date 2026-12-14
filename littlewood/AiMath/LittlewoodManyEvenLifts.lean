module

public import AiMath.LittlewoodCompanionCounts
public import AiMath.LittlewoodTwoBlockConcentration
public import AiMath.LittlewoodUniformInstances

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The probability estimate in (2.5) on the full product lift space. The
proof uses the two marginal bit laws and Cauchy--Schwarz; the low and high
blocks may be dependent. Its prefactor one is stronger than the paper needs. -/
theorem many_even_lift_probability {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true) :
    uniformProbability (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      4*companionTwoCount a w.1 b w.2 ≤ companionEvenCount a b) ≤
      Real.exp (-(companionEvenCount a b:ℝ)/32) := by
  let S := lowBlockSelection e (fun j => (rawCompanionParity a b).coeff j=0)
  let T := highBlockSelection d e (fun j => (rawCompanionParity a b).coeff j=0)
  let X := fun w : (Fin d → Bool) × (Fin e → Bool) =>
    selectedTrueCount S (lowCompanionBits a w.1 b w.2)
  let Y := fun w : (Fin d → Bool) × (Fin e → Bool) =>
    selectedTrueCount T (highCompanionBits a w.1 b w.2)
  have hX : uniformAverage (fun w => (1/4:ℝ)^(X w))=(5/8:ℝ)^S.card := by
    change uniformAverage (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      (1/4:ℝ)^selectedTrueCount S (lowCompanionBits a w.1 b w.2)) = _
    rw [lowCompanionBits_uniformAverage a b hd ha (fun v => (1/4:ℝ)^selectedTrueCount S v)]
    have hm := uniformAverage_selectedTrueWeight S (1/4:ℝ)
    norm_num at hm
    exact (uniformAverage_fintype_congr _ _ _).trans hm
  have hY : uniformAverage (fun w => (1/4:ℝ)^(Y w))=(5/8:ℝ)^T.card := by
    change uniformAverage (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      (1/4:ℝ)^selectedTrueCount T (highCompanionBits a w.1 b w.2)) = _
    rw [highCompanionBits_uniformAverage a b he hb (fun v => (1/4:ℝ)^selectedTrueCount T v)]
    have hm := uniformAverage_selectedTrueWeight T (1/4:ℝ)
    norm_num at hm
    exact (uniformAverage_fintype_congr _ _ _).trans hm
  have hE : companionEvenCount a b=S.card+T.card := companionEvenCount_blocks a b hd he ha hb
  have hC (w : (Fin d → Bool) × (Fin e → Bool)) :
      companionTwoCount a w.1 b w.2=X w+Y w := companionTwoCount_blocks a w.1 b w.2 hd he ha hb
  have hpred : (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      4*companionTwoCount a w.1 b w.2 ≤ companionEvenCount a b) =
      (fun w => 4*(X w+Y w) ≤ S.card+T.card) := by
    funext w
    rw [hC,hE]
  rw [hpred,hE]
  simpa only [Nat.cast_add] using two_block_quarter_tail X Y S.card T.card hX hY

/-- Multiplication by the odd endpoint unit does not change the class two
modulo four. This connects the raw and normalized companions on all lifts. -/
theorem odd_lift_mul_eq_two_iff : ∀ (u : Bool) (z : ZMod 4),
    liftCoefficient true u*z=2 ↔ z=2 := by decide

noncomputable def normalizedLiftCompanion {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) : (ZMod 4)[X] :=
  C ((liftPolynomial b V).coeff 0)*rawLiftCompanion a U b V

theorem normalizedLiftCompanion_is_two_iff {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (he : 0<e) (hb : b ⟨0,he⟩=true) (j : ℕ) :
    (normalizedLiftCompanion a U b V).coeff j=2 ↔ (rawLiftCompanion a U b V).coeff j=2 := by
  rw [normalizedLiftCompanion,coeff_C_mul,liftPolynomial_coeff_low b V 0 he,hb]
  exact odd_lift_mul_eq_two_iff _ _

/-- Literal normalized-companion version of the event in manuscript (2.5). -/
theorem normalized_many_even_lift_probability {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true) :
    uniformProbability (fun w : (Fin d → Bool) × (Fin e → Bool) =>
      4*((Finset.range (d+e+1)).filter
        (fun j => (normalizedLiftCompanion a w.1 b w.2).coeff j=2)).card ≤ companionEvenCount a b) ≤
      Real.exp (-(companionEvenCount a b:ℝ)/32) := by
  have hcount (U : Fin d → Bool) (V : Fin e → Bool) :
      ((Finset.range (d+e+1)).filter
        (fun j => (normalizedLiftCompanion a U b V).coeff j=2)).card=companionTwoCount a U b V := by
    unfold companionTwoCount
    congr 1
    ext j
    simp only [Finset.mem_filter,normalizedLiftCompanion_is_two_iff a U b V he hb]
  simp_rw [hcount]
  exact many_even_lift_probability a b hd he ha hb

#print axioms many_even_lift_probability
#print axioms normalized_many_even_lift_probability
end AiMath.Littlewood
