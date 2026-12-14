module

public import AiMath.QuantumHammingPreparationGates
public import AiMath.QuantumHammingLayerSupport
public import AiMath.QuantumHammingCoefficients

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- The selected input basis vector is `true` (the radial up port).
Only the known two real coefficients enter this gate. -/
noncomputable def radialCoinUnitary (a b : ℝ) (h : a^2+b^2=1) :
    EuclideanSpace ℂ Bool≃ₗᵢ[ℂ]EuclideanSpace ℂ Bool :=
  prepareUnitary true (ancillaTarget b a)
    (ancillaTarget_norm b a (by nlinarith [h]))

 theorem radialCoinUnitary_up (a b : ℝ) (h : a^2+b^2=1) :
    radialCoinUnitary a b h (ket true)=ancillaTarget b a :=
  prepareUnitary_ket true (ancillaTarget b a)
    (ancillaTarget_norm b a (by nlinarith [h]))

/-- A direct sum of known two-dimensional gates, selected by matching size.
In particular this construction is independent of the oracle input `x`. -/
noncomputable def matchingPreparationCoin (n : ℕ) (a b : ℕ→ℝ)
    (h : ∀j,(a j)^2+(b j)^2=1) :
    EuclideanSpace ℂ (MatchingCoin n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingCoin n) :=
  fiberUnitary (Equiv.prodComm Bool (Matching n))
    (fun M=>radialCoinUnitary (a M.val.card) (b M.val.card) (h M.val.card))

 theorem matchingPreparationCoin_radial (n j : ℕ) (x : Cube n)
    (a b : ℕ→ℝ) (h : ∀j,(a j)^2+(b j)^2=1) :
    matchingPreparationCoin n a b h (matchingRadialCoinState n j x true)=
      (a j:ℂ) • matchingRadialCoinState n j x true+
      (b j:ℂ) • matchingRadialCoinState n j x false := by
  ext ⟨c,M⟩
  rw [matchingPreparationCoin,fiberUnitary_apply]
  change (radialCoinUnitary (a M.val.card) (b M.val.card) (h M.val.card)
    (WithLp.toLp 2 (fun d=>(gramFlag true (matchingLayerFullState n j x)).ofLp (d,M)))).ofLp c=_
  have hs : (WithLp.toLp 2 (fun d=>(gramFlag true
      (matchingLayerFullState n j x)).ofLp (d,M)))=
      (matchingLayerFullState n j x).ofLp M • ket true := by
    ext d
    cases d <;> simp [gramFlag_apply,ket_apply]
  rw [hs,map_smul,radialCoinUnitary_up]
  by_cases hM:M.val.card=j
  · simp only [hM]
    cases c <;> simp [ancillaTarget,matchingRadialCoinState,gramFlag_apply,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
  · have hz : (matchingLayerFullState n j x).ofLp M=0 := by
      rw [matchingLayerFullState_apply,if_neg hM]
    cases c <;> simp [hz,ancillaTarget,matchingRadialCoinState,gramFlag_apply,
      PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

/-- A genuine free unitary on the entire physical port space. Its specified
radial action follows from the already constructed isometry `J`; no claim
that an arbitrary weighted state is freely preparable is used. -/
 theorem matchingPreparationCoin_physical (n : ℕ) (a b : ℕ→ℝ)
    (h : ∀j,(a j)^2+(b j)^2=1) :
    ∃ V : EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n),
      ∀j x,V (matchingRadialPhysicalState n j x true)=
        (a j:ℂ) •matchingRadialPhysicalState n j x true+
        (b j:ℂ) •matchingRadialPhysicalState n j x false := by
  obtain ⟨V,hV⟩:=hamming_unitary_lift_isometry (matchingMergeIsometry n)
    (matchingPreparationCoin n a b h)
  refine ⟨V,fun j x=>?_⟩
  change V (matchingMergeIsometry n (matchingRadialCoinState n j x true))=_
  rw [hV,matchingPreparationCoin_radial,map_add,map_smul,map_smul]
  rfl

/-- Outside its physical parameter range the known coin is the identity on up.
The default is essential to obtain a unitary on *all* basis matchings. -/
noncomputable def preparationChiUp (n : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  if 0<(n:ℝ)-2*j ∧ |b|<(n:ℝ)-2*j then chiUp n b j else 1

noncomputable def preparationChiDown (n : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  if 0<(n:ℝ)-2*j ∧ |b|<(n:ℝ)-2*j then chiDown n b j else 0

 theorem preparationChi_norm (n : ℕ) (b : ℝ) (j : ℕ) :
    (preparationChiUp n b j)^2+(preparationChiDown n b j)^2=1 := by
  unfold preparationChiUp preparationChiDown
  split_ifs with h
  · exact chi_norm_sq h.1 h.2
  · norm_num

 theorem preparationChi_physical (n : ℕ) (b : ℝ) :
    ∃ V : EuclideanSpace ℂ (MatchingWalkPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (MatchingWalkPort n),
      ∀(j:ℕ) (x:Cube n),0<(n:ℝ)-2*j→|b|<(n:ℝ)-2*j→
        V (matchingRadialPhysicalState n j x true)=
        (chiUp n b j:ℂ) •matchingRadialPhysicalState n j x true+
        (chiDown n b j:ℂ) •matchingRadialPhysicalState n j x false := by
  obtain ⟨V,hV⟩:=matchingPreparationCoin_physical n
    (preparationChiUp n b) (preparationChiDown n b) (preparationChi_norm n b)
  refine ⟨V,fun j x hr hb=>?_⟩
  simpa [preparationChiUp,preparationChiDown,hr,hb] using hV j x

#print axioms matchingPreparationCoin_radial
#print axioms matchingPreparationCoin_physical
#print axioms preparationChi_physical
end AiMath.Quantum.Hamming
