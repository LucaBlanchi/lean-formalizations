module

public import AiMath.LittlewoodBinaryCompanionUnion
public import AiMath.LittlewoodManyEvenImage
public import AiMath.LittlewoodBinaryWordData

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Actual integral companions above fixed lift pairs, after removing the
single sparse event. This definition does not presume compatibility tests. -/
def HasNonsparseCompanionAbove {d e : ℕ} (a U : Fin d → Bool) (b V : Fin e → Bool) (ℓ : ℕ) : Prop :=
  ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧ A.natDegree=d ∧ B.natDegree=e ∧
    liftPolynomial a U=A.map (Int.castRingHom (ZMod 4)) ∧
    liftPolynomial b V=B.map (Int.castRingHom (ZMod 4)) ∧
    ∃ v : Fin (d+e) → Bool, A*B=signPolynomial v ∧
      A*normalizedReciprocal B≠normalizedReciprocal (signPolynomial v) ∧
      ¬HasSparseLargeDivisor (d+e) ℓ (signPolynomial v)

theorem nonsparse_companion_is_sign_factorization {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool) (ℓ : ℕ)
    (h : HasNonsparseCompanionAbove a U b V ℓ) : HasSignFactorizationAbove a U b V := by
  obtain ⟨A,B,hA,hB,hd,he,ha,hb,v,hAB,_hne,_hs⟩ := h
  exact ⟨A,B,hA,hB,hd,he,ha,hb,v,hAB⟩

/-- Fixed binary factors have exactly the degrees of every monic integer
factor lying above them. In particular impossible degree orders give no event. -/
theorem fixed_binary_companion_degree_constraints {N : ℕ}
    (F : BinaryFactorization (allOnes N)) (v : Fin N → Bool)
    (hv : HasFixedBinaryCompanion F v) :
    0<F.val.1.natDegree ∧ 0<F.val.2.natDegree ∧ F.val.1.natDegree≤F.val.2.natDegree := by
  obtain ⟨A,B,hA,hB,hma,hmb,_hAB,hd,he,horder,_hneq⟩ := hv
  have hAd : A.natDegree=F.val.1.natDegree := by
    rw [← hA.natDegree_map (Int.castRingHom (ZMod 2)),hma]
  have hBe : B.natDegree=F.val.2.natDegree := by
    rw [← hB.natDegree_map (Int.castRingHom (ZMod 2)),hmb]
  omega

/-- Cover every fixed-family nonsparse sign polynomial by an actual pair of
lifts, with the original sign word recovered by the multiplication map. -/
theorem fixed_binary_nonsparse_lift_cover {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (F : BinaryFactorization (allOnes (d+e)))
    (ha : binaryPolynomial a=F.val.1) (hb : binaryPolynomial b=F.val.2)
    (ℓ : ℕ) (v : Fin (d+e) → Bool)
    (hv : HasFixedBinaryCompanion F v ∧ ¬HasSparseLargeDivisor (d+e) ℓ (signPolynomial v)) :
    ∃ w : (Fin d → Bool) × (Fin e → Bool), HasNonsparseCompanionAbove a w.1 b w.2 ℓ ∧
      v=liftPairWord a b w := by
  obtain ⟨hv,hs⟩ := hv
  obtain ⟨A,B,hA,hB,hma,hmb,hAB,_hd,_he,_horder,hneq⟩ := hv
  have hAd : A.natDegree=d := by
    rw [← hA.natDegree_map (Int.castRingHom (ZMod 2)),hma,← ha,binaryPolynomial_natDegree]
  have hBe : B.natDegree=e := by
    rw [← hB.natDegree_map (Int.castRingHom (ZMod 2)),hmb,← hb,binaryPolynomial_natDegree]
  have hra (i : Fin d) : (A.coeff i.val:ZMod 2)=(bitInt (a i):ZMod 2) := by
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) (hma.trans ha.symm)
    simpa [binaryPolynomial,ofFn_coeff_eq_val_of_lt _ i.isLt,ne_of_lt i.isLt] using hc
  have hrb (i : Fin e) : (B.coeff i.val:ZMod 2)=(bitInt (b i):ZMod 2) := by
    have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) (hmb.trans hb.symm)
    simpa [binaryPolynomial,ofFn_coeff_eq_val_of_lt _ i.isLt,ne_of_lt i.isLt] using hc
  obtain ⟨w,hw,hmA,hmB⟩ := integral_factorization_in_image a b A B hA hB hAd hBe hra hrb v hAB.symm
  exact ⟨w,⟨A,B,hA,hB,hAd,hBe,hmA,hmB,v,hAB.symm,hneq,hs⟩,hw.symm⟩

/-- Image transport to the actual uniform sign model. Collisions of the
multiplication map are allowed, and its domain and codomain both have 2^N words. -/
theorem fixed_binary_nonsparse_probability_le_lifts {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (F : BinaryFactorization (allOnes (d+e)))
    (ha : binaryPolynomial a=F.val.1) (hb : binaryPolynomial b=F.val.2) (ℓ : ℕ) :
    uniformProbability (fun v : Fin (d+e) → Bool => HasFixedBinaryCompanion F v ∧
      ¬HasSparseLargeDivisor (d+e) ℓ (signPolynomial v)) ≤
      uniformProbability (fun w : (Fin d → Bool) × (Fin e → Bool) =>
        HasNonsparseCompanionAbove a w.1 b w.2 ℓ) := by
  have himage := uniformProbability_exists_image_le (liftPairWord a b)
    (id : (Fin (d+e) → Bool) → (Fin (d+e) → Bool)) Function.injective_id
    (fun w : (Fin d → Bool) × (Fin e → Bool) => HasNonsparseCompanionAbove a w.1 b w.2 ℓ)
  have hratio : ((Fintype.card ((Fin d → Bool) × (Fin e → Bool)):ℝ) /
      Fintype.card (Fin (d+e) → Bool))=1 := by
    rw [lift_pair_card]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [hratio,mul_one] at himage
  apply le_trans (uniformProbability_mono (fun v hv =>
    fixed_binary_nonsparse_lift_cover a b F ha hb ℓ v hv))
  exact himage

#print axioms fixed_binary_nonsparse_probability_le_lifts
end AiMath.Littlewood
