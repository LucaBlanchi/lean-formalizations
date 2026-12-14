module

public import AiMath.QuantumHammingWalkOneQuery

@[expose] public section

namespace AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

/-- The actual full sampler, with all matching blocks and the empty-down
dummy, is an involution. This is derived from its literal phase factor. -/
theorem matchingPhysicalSampler_involutive (n : ℕ) (x : Cube n) :
    Function.Involutive (matchingPhysicalSampler n x) := by
  intro v
  unfold matchingPhysicalSampler
  simp only [LinearIsometryEquiv.symm_apply_apply]
  calc
    _ = walkSamplerUnitary n ((walkSamplerUnitary n).symm v) := by
      congr 1
      ext p
      change (optionPhase (walkSignal n p) x:ℂ)*
        ((optionPhase (walkSignal n p) x:ℂ)*((walkSamplerUnitary n).symm v).ofLp p)=
          ((walkSamplerUnitary n).symm v).ofLp p
      cases hs : walkSignal n p with
      | none=>simp [optionPhase]
      | some i=>cases hx : x i <;> simp [optionPhase,hx,bitSign]
    _ = _ := (walkSamplerUnitary n).apply_symm_apply v

 theorem matchingPhysicalSampler_add (n : ℕ) (x : Cube n)
    (v w : EuclideanSpace ℂ (MatchingWalkPort n)) :
    matchingPhysicalSampler n x (v+w)=matchingPhysicalSampler n x v+matchingPhysicalSampler n x w := by
  unfold matchingPhysicalSampler
  rw [map_add (walkSamplerUnitary n).symm,←map_add (walkSamplerUnitary n)]
  congr 1
  ext p
  change (optionPhase (walkSignal n p) x:ℂ)*
    (((walkSamplerUnitary n).symm v).ofLp p+((walkSamplerUnitary n).symm w).ofLp p)=
      (optionPhase (walkSignal n p) x:ℂ)*((walkSamplerUnitary n).symm v).ofLp p+
      (optionPhase (walkSignal n p) x:ℂ)*((walkSamplerUnitary n).symm w).ofLp p
  ring

 theorem matchingPhysicalSampler_smul (n : ℕ) (x : Cube n) (c : ℂ)
    (v : EuclideanSpace ℂ (MatchingWalkPort n)) :
    matchingPhysicalSampler n x (c •v)=c •matchingPhysicalSampler n x v := by
  unfold matchingPhysicalSampler
  rw [map_smul (walkSamplerUnitary n).symm,←map_smul (walkSamplerUnitary n)]
  congr 1
  ext p
  change (optionPhase (walkSignal n p) x:ℂ)*(c*((walkSamplerUnitary n).symm v).ofLp p)=
    c*((optionPhase (walkSignal n p) x:ℂ)*((walkSamplerUnitary n).symm v).ofLp p)
  ring

#print axioms matchingPhysicalSampler_involutive
end AiMath.Quantum.Hamming
