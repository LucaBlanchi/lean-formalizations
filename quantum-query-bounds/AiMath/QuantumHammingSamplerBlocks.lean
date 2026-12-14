module

public import AiMath.QuantumHammingPhysicalSamplerAlgebra
public import AiMath.QuantumHammingSamplerFail

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

noncomputable def matchingPortSlice (n : ℕ) (M : Matching n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) :
    EuclideanSpace ℂ (HammingSamplerPort (residualCount M)) :=
  WithLp.toLp 2 (fun p=>v.ofLp (some ⟨M,p⟩))

/-- Coherent control acts blockwise on the actual finite port coordinates;
the matching control register is never measured. -/
theorem matchingPhysicalSampler_block (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) (M : Matching n)
    (p : HammingSamplerPort (residualCount M)) :
    (matchingPhysicalSampler n x v).ofLp (some ⟨M,p⟩)=
      (residualSamplerUnitary M (WithLp.toLp 2 (fun q=>
        (optionPhase ((hammingSamplerSignal (residualCount M) q).map (residualRoute M)) x:ℂ)*
          ((residualSamplerUnitary M).symm (matchingPortSlice n M v)).ofLp q))).ofLp p := rfl

 theorem matchingPhysicalSampler_dummy (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) :
    (matchingPhysicalSampler n x v).ofLp none=v.ofLp none := by
  change (optionPhase none x:ℂ)*v.ofLp none=v.ofLp none
  simp [optionPhase]

 theorem residualSamplerUnitary_nonempty {n : ℕ} (M : Matching n) (hr : 0<residualCount M) :
    letI : NeZero (residualCount M) :=⟨hr.ne'⟩
    residualSamplerUnitary M=hammingSamplerUnitary (residualCount M) := by
  letI : NeZero (residualCount M) :=⟨hr.ne'⟩
  unfold residualSamplerUnitary
  rw [dif_neg hr.ne']

 theorem matchingPhysicalSampler_block_nonempty (n : ℕ) (x : Cube n)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) (M : Matching n)
    (hr : 0<residualCount M) (p : HammingSamplerPort (residualCount M)) :
    letI : NeZero (residualCount M) :=⟨hr.ne'⟩
    (matchingPhysicalSampler n x v).ofLp (some ⟨M,p⟩)=
      (hammingSamplerK (residualCount M) (fun i=>x (residualRoute M i))
        (matchingPortSlice n M v)).ofLp p := by
  letI : NeZero (residualCount M) :=⟨hr.ne'⟩
  simp only [matchingPhysicalSampler_block,residualSamplerUnitary_nonempty M hr,hammingSamplerK_apply]
  apply congrArg (fun z : EuclideanSpace ℂ (HammingSamplerPort (residualCount M))=>
    (hammingSamplerUnitary (residualCount M) z).ofLp p)
  ext q
  rw [hammingSignalUnitary_apply]
  change (optionPhase ((hammingSamplerSignal (residualCount M) q).map (residualRoute M)) x:ℂ)*_=_
  rw [hamming_optionPhase_route]

noncomputable def matchingFailureState (n : ℕ) (a : Matching n→ℂ) :
    EuclideanSpace ℂ (MatchingWalkPort n) := WithLp.toLp 2
  (fun p=>match p with | none=>0 | some ⟨M,none⟩=>a M | some ⟨_,some _⟩=>0)

 theorem matchingPortSlice_failure (n : ℕ) (a : Matching n→ℂ) (M : Matching n) :
    matchingPortSlice n M (matchingFailureState n a)=a M •Cslib.Quantum.ket none := by
  ext p
  cases p <;> simp [matchingPortSlice,matchingFailureState,Cslib.Quantum.ket_apply]

 theorem matchingPhysicalSampler_failure_nonempty (n : ℕ) (x : Cube n)
    (a : Matching n→ℂ) (M : Matching n) (hr : 0<residualCount M)
    (p : HammingSamplerPort (residualCount M)) :
    letI : NeZero (residualCount M) :=⟨hr.ne'⟩
    (matchingPhysicalSampler n x (matchingFailureState n a)).ofLp (some ⟨M,p⟩)=
      a M*(hammingSamplerK (residualCount M) (fun i=>x (residualRoute M i))
        (Cslib.Quantum.ket none)).ofLp p := by
  letI : NeZero (residualCount M) :=⟨hr.ne'⟩
  rw [matchingPhysicalSampler_block_nonempty n x _ M hr,matchingPortSlice_failure,map_smul]
  rfl

#print axioms matchingPhysicalSampler_block_nonempty
#print axioms matchingPhysicalSampler_dummy
end AiMath.Quantum.Hamming
