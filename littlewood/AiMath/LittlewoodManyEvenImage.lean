module

public import AiMath.LittlewoodManyEvenIntegral
public import OdlyzkoPoonen.Probability.ImageBound

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The actual sign-polynomial event for a fixed pair of binary reductions.
All monic integer factors of the specified degrees are permitted. -/
def HasFixedReductionFactorization {d e : ℕ} (a : Fin d → Bool) (b : Fin e → Bool)
    (v : Fin (d+e) → Bool) : Prop :=
  ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ A.natDegree=d ∧ B.natDegree=e ∧
    (∀ i : Fin d, (A.coeff i.val:ZMod 2)=(bitInt (a i):ZMod 2)) ∧
    (∀ i : Fin e, (B.coeff i.val:ZMod 2)=(bitInt (b i):ZMod 2)) ∧ A*B=signPolynomial v

/-- A fixed-reduction sign factorization is covered by the images of the
actual realizable lift pairs, with no injectivity of multiplication assumed. -/
theorem fixed_reduction_factorization_covered {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (v : Fin (d+e) → Bool)
    (hv : HasFixedReductionFactorization a b v) :
    ∃ w : (Fin d → Bool) × (Fin e → Bool), HasSignFactorizationAbove a w.1 b w.2 ∧
      v=liftPairWord a b w := by
  obtain ⟨A,B,hA,hB,hd,he,ha,hb,hAB⟩ := hv
  obtain ⟨w,hw,hmA,hmB⟩ := integral_factorization_in_image a b A B hA hB hd he ha hb v hAB
  exact ⟨w,⟨A,B,hA,hB,hd,he,hmA,hmB,v,hAB⟩,hw.symm⟩

/-- Transport the lift bound back to the original uniform sign model. The
space sizes are equal to 2^(d+e), so collisions in the image cause no loss. -/
theorem fixed_reduction_factorization_probability_le_lifts {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) :
    uniformProbability (HasFixedReductionFactorization a b) ≤
      uniformProbability (fun w : (Fin d → Bool) × (Fin e → Bool) =>
        HasSignFactorizationAbove a w.1 b w.2) := by
  have himage := uniformProbability_exists_image_le (liftPairWord a b)
    (id : (Fin (d+e) → Bool) → (Fin (d+e) → Bool)) Function.injective_id
    (fun w : (Fin d → Bool) × (Fin e → Bool) => HasSignFactorizationAbove a w.1 b w.2)
  have hratio : ((Fintype.card ((Fin d → Bool) × (Fin e → Bool)):ℝ) /
      Fintype.card (Fin (d+e) → Bool))=1 := by
    rw [lift_pair_card]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [hratio,mul_one] at himage
  apply le_trans (uniformProbability_mono (fun v hv => fixed_reduction_factorization_covered a b v hv))
  exact himage

/-- Many-even branch of §2.3 in the original sign-polynomial model, after
covering every actual factorization with the fixed binary reductions. -/
theorem fixed_reduction_many_even_probability {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (hd : 0<d) (he : 0<e)
    (hab : binaryPolynomial a*binaryPolynomial b=allOnes (d+e)) :
    uniformProbability (HasFixedReductionFactorization a b) ≤
      Real.exp (-(companionEvenCount a b:ℝ)/32) :=
  (fixed_reduction_factorization_probability_le_lifts a b).trans
    (sign_factorization_many_even_probability a b hd he hab)

theorem fixed_reduction_many_even_probability_at_rate {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (hd : 0<d) (he : 0<e)
    (hab : binaryPolynomial a*binaryPolynomial b=allOnes (d+e))
    (δ : ℝ) (hE : δ*((d+e:ℕ):ℝ) ≤ companionEvenCount a b) :
    uniformProbability (HasFixedReductionFactorization a b) ≤ Real.exp (-δ*((d+e:ℕ):ℝ)/32) :=
  (fixed_reduction_factorization_probability_le_lifts a b).trans
    (sign_factorization_probability_of_many_even a b hd he hab δ hE)

#print axioms fixed_reduction_many_even_probability
end AiMath.Littlewood
