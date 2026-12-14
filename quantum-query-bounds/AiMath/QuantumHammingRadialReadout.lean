module

public import AiMath.QuantumHammingRadialOrthonormal
public import AiMath.QuantumHammingMatchingColors
public import AiMath.QuantumHammingReadoutMass

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

def decodeWalkMatching (n : ℕ) (p : MatchingWalkPort n) : Matching n :=
  ((mergeLabel n p).map Prod.snd).getD (emptyMatching n)

/-- A nonzero radial basis coordinate always decodes to a colorful matching
of its own layer. This includes predecessor fibers and the empty-down dummy. -/
theorem radialPhysical_decode_support {n j : ℕ} (x : Cube n) (coin : Bool)
    (p : MatchingWalkPort n)
    (hne : (matchingRadialPhysicalState n j x coin).ofLp p ≠ 0) :
    Colorful x (decodeWalkMatching n p) ∧ (decodeWalkMatching n p).val.card=j := by
  rw [matchingRadialPhysicalState,matchingMergeIsometry_apply] at hne
  cases hl : mergeLabel n p with
  | none => simp [hl] at hne
  | some q =>
    rcases q with ⟨c,M⟩
    simp only [hl] at hne
    have hv : (matchingRadialCoinState n j x coin).ofLp (c,M) ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    rw [matchingRadialCoinState,gramFlag_apply] at hv
    have hc : c=coin := by
      by_contra hh
      exact hv (by simp [hh])
    simp only [if_pos hc] at hv
    rw [matchingLayerFullState_apply] at hv
    have hcard : M.val.card=j := by
      by_contra hh
      exact hv (by simp [hh])
    simp only [if_pos hcard] at hv
    have hw : hWeight x M ≠ 0 := by
      intro hz
      exact hv (by simp [hz])
    simpa only [decodeWalkMatching,hl,Option.map_some,Option.getD_some] using
      And.intro ((hWeight_ne_zero_iff x M).mp hw) hcard

theorem radialEmbedding_apply (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (RadialIndex n x)) (p : MatchingWalkPort n) :
    (matchingRadialEmbedding n x v).ofLp p=
      ∑ r, v.ofLp r*(matchingRadialPhysicalState n r.1.val x r.2).ofLp p := by
  change (∑ r, v.ofLp r • matchingRadialFrame n x r).ofLp p=_
  simp [matchingRadialFrame]

/-- The ideal packet vanishes on every bad matching readout whenever all
its supported layers imply Good. No claim is made about support of the
actual perturbed quantum state. -/
theorem radialEmbedding_bad_coordinate_zero {n : ℕ} (x : Cube n)
    (v : EuclideanSpace ℂ (RadialIndex n x)) (Good : Matching n → Prop)
    (hgood : ∀ r : RadialIndex n x, v.ofLp r ≠ 0 → ∀ M : Matching n,
      Colorful x M → M.val.card=r.1.val → Good M)
    (p : MatchingWalkPort n) (hbad : ¬Good (decodeWalkMatching n p)) :
    (matchingRadialEmbedding n x v).ofLp p=0 := by
  rw [radialEmbedding_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hv : v.ofLp r=0
  · simp [hv]
  · have hb : (matchingRadialPhysicalState n r.1.val x r.2).ofLp p=0 := by
      by_contra hh
      obtain ⟨hcolor,hcard⟩ := radialPhysical_decode_support x r.2 p hh
      exact hbad (hgood r hv _ hcolor hcard)
    simp [hb]

theorem matching_bad_mass_le_radial_distance {n : ℕ} (x : Cube n)
    (v : EuclideanSpace ℂ (RadialIndex n x))
    (actual : EuclideanSpace ℂ (MatchingWalkPort n)) (Good : Matching n → Prop)
    (hgood : ∀ r : RadialIndex n x, v.ofLp r ≠ 0 → ∀ M : Matching n,
      Colorful x M → M.val.card=r.1.val → Good M) :
    (∑ p, if Good (decodeWalkMatching n p) then 0 else Complex.normSq (actual.ofLp p)) ≤
      ‖actual-matchingRadialEmbedding n x v‖^2 := by
  have hh := bad_basis_mass_le_distance_sq actual (matchingRadialEmbedding n x v)
    (fun p => ¬Good (decodeWalkMatching n p))
    (fun p hp => radialEmbedding_bad_coordinate_zero x v Good hgood p hp)
  simpa only [ite_not] using hh

#print axioms radialPhysical_decode_support
#print axioms radialEmbedding_bad_coordinate_zero
#print axioms matching_bad_mass_le_radial_distance
end
end AiMath.Quantum.Hamming
