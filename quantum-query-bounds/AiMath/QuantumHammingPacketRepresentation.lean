module

public import AiMath.QuantumHammingSampledField
public import AiMath.QuantumHammingDimensionGeometry
public import AiMath.QuantumHammingEstimatedCoinWord
public import AiMath.QuantumHammingDiscretePacket

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section

theorem sampledPacket_eq_full_packet {n : ℕ} (x : Cube n) (f : ℝ → ℝ)
    (hzero : ∀ j : Fin (n+1), min (colorSet x false).card (colorSet x true).card < j.val → f (j.val:ℝ)=0) :
    sampledPhysicalPacket n x f=
      estimatedChiPacket n (radialBias x) (fun j => f (j.val:ℝ)) x := by
  let term := fun j : ℕ => (f (j:ℝ):ℂ) •
    ((chiUp n (radialBias x) j:ℂ) • matchingRadialPhysicalState n j x true+
      (chiDown n (radialBias x) j:ℂ) • matchingRadialPhysicalState n j x false)
  have he : sampledPhysicalPacket n x f=
      ∑ j : Fin (min (colorSet x false).card (colorSet x true).card+1), term j.val := by
    change (∑ r : RadialIndex n x, (sampledRadialPacket n x f).ofLp r •
      matchingRadialPhysicalState n r.1.val x r.2)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp only [sampledRadialPacket,WithLp.ofLp_toLp,Bool.false_eq_true,ite_false,ite_true]
    dsimp only [term]
    push_cast
    module
  rw [he]
  change (∑ j : Fin (min (colorSet x false).card (colorSet x true).card+1), term j.val)=
    ∑ j : Fin (n+1), term j.val
  rw [Fin.sum_univ_eq_sum_range term,Fin.sum_univ_eq_sum_range term]
  have hsize := radial_twice_size_le x (le_refl (min (colorSet x false).card (colorSet x true).card))
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hjN hjM
  have hj : min (colorSet x false).card (colorSet x true).card < j := by
    have hh : ¬j < min (colorSet x false).card (colorSet x true).card+1 :=
      fun h => hjM (Finset.mem_range.mpr h)
    omega
  have hz := hzero ⟨j,Finset.mem_range.mp hjN⟩ hj
  simp [term,hz]

theorem discretePacket_full_representation {n : ℕ} (x : Cube n) {ell : ℝ}
    (hell : 0 < ell) (hwall : 3*ell ≤ ((n:ℝ)-|radialBias x|)/2) :
    sampledPhysicalPacket n x (discretePacketProfile (n+1) ell)=
      estimatedChiPacket n (radialBias x) (fun j => discretePacketProfile (n+1) ell (j.val:ℝ)) x := by
  apply sampledPacket_eq_full_packet
  intro j hj
  by_contra hn
  have hband := (discretePacketProfile_band hell hn).2
  have hm := radialMinority_eq_wall x
  have hjR : ((min (colorSet x false).card (colorSet x true).card:ℕ):ℝ) < (j.val:ℝ) :=
    by exact_mod_cast hj
  linarith

theorem zeroExtended_initialProfile_eq {n b ell : ℝ} {N : ℕ}
    (hell : 0 < ell) (hwall : 3*ell ≤ (n-|b|)/2) :
    zeroExtendedTransportProfile n b (initialProfile n b (discretePacketProfile N ell)) 0=
      discretePacketProfile N ell := by
  funext y
  by_cases hy : y < (n-|b|)/2
  · simp only [zeroExtendedTransportProfile,if_pos hy]
    exact initialProfile_transport_zero hy
  · have hz : discretePacketProfile N ell y=0 := by
      by_contra hn
      have hh := (discretePacketProfile_band hell hn).2
      linarith [le_of_not_gt hy]
    simp [zeroExtendedTransportProfile,hy,hz]

#print axioms discretePacket_full_representation
#print axioms zeroExtended_initialProfile_eq
end
end AiMath.Quantum.Hamming
