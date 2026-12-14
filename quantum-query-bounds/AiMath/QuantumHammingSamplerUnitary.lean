module

public import AiMath.QuantumHammingSamplerCompletion
public import AiMath.QuantumQueryInterrogation

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity Matrix

noncomputable def hammingSamplerSignal (r : ℕ) : HammingSamplerPort r→Option (Fin r)
  | none => none
  | some (i,j) => if i=j then some i else none

noncomputable def hammingSignalMatrix (r : ℕ) (x : Cube r) :
    Matrix (HammingSamplerPort r) (HammingSamplerPort r) ℂ :=
  Matrix.diagonal (fun p=>(optionPhase (hammingSamplerSignal r p) x:ℂ))

 theorem hammingSignalMatrix_unitary (r : ℕ) (x : Cube r) :
    (hammingSignalMatrix r x)ᴴ*hammingSignalMatrix r x=1 := by
  rw [hammingSignalMatrix,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p=q
  · subst q
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    change star (optionPhase (hammingSamplerSignal r p) x:ℂ)*
      (optionPhase (hammingSamplerSignal r p) x:ℂ)=1
    cases hs : hammingSamplerSignal r p with
    | none => simp [optionPhase]
    | some i => cases hx : x i <;> simp [optionPhase,hx,bitSign]
  · simp [Matrix.diagonal_apply,hpq]

noncomputable def hammingSignalUnitary (r : ℕ) (x : Cube r) :
    EuclideanSpace ℂ (HammingSamplerPort r)≃ₗᵢ[ℂ]EuclideanSpace ℂ (HammingSamplerPort r) :=
  unitaryEquivOfMatrix ⟨hammingSignalMatrix r x,
    Matrix.mem_unitaryGroup_iff'.mpr (hammingSignalMatrix_unitary r x)⟩

 theorem hammingSignalUnitary_apply (r : ℕ) (x : Cube r)
    (v : EuclideanSpace ℂ (HammingSamplerPort r)) (p : HammingSamplerPort r) :
    (hammingSignalUnitary r x v).ofLp p=(optionPhase (hammingSamplerSignal r p) x:ℂ)*v.ofLp p := by
  rw [hammingSignalUnitary,unitaryEquivOfMatrix_apply]
  exact Matrix.mulVec_diagonal _ _ p

 theorem hammingSignalUnitary_embedded (r : ℕ) (x : Cube r) (v : EuclideanSpace ℂ (Fin r)) :
    hammingSignalUnitary r x
        (AiMath.QuantumAGZCompat.extendByZero (hammingSamplerInput r) v)=
      AiMath.QuantumAGZCompat.extendByZero (hammingSamplerInput r)
        (WithLp.toLp 2 (fun i=>(bitSign (x i):ℂ)*v.ofLp i)) := by
  classical
  ext p
  rw [hammingSignalUnitary_apply]
  by_cases hp : p∈Set.range (hammingSamplerInput r)
  · obtain ⟨i,rfl⟩ := hp
    rw [agz_extend_apply_emb,agz_extend_apply_emb]
    change (optionPhase (if i=i then some i else none) x:ℂ)*v.ofLp i=
      (bitSign (x i):ℂ)*v.ofLp i
    simp [optionPhase]
  · rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hp,
      AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hp,mul_zero]

/-- The sampler is a global unitary on the full finite port space. Its only
input-dependent factor is the explicitly labelled phase operator. -/
noncomputable def hammingSamplerK (r : ℕ) [NeZero r] (x : Cube r) :
    EuclideanSpace ℂ (HammingSamplerPort r)≃ₗᵢ[ℂ]EuclideanSpace ℂ (HammingSamplerPort r) :=
  (hammingSamplerUnitary r).symm.trans
    ((hammingSignalUnitary r x).trans (hammingSamplerUnitary r))

 theorem hammingSamplerK_apply (r : ℕ) [NeZero r] (x : Cube r)
    (v : EuclideanSpace ℂ (HammingSamplerPort r)) :
    hammingSamplerK r x v=hammingSamplerUnitary r
      (hammingSignalUnitary r x ((hammingSamplerUnitary r).symm v)) := rfl

/-- Exact action on the signal space, derived from the completed finite
sampler rather than postulated as a radial-walk recurrence. -/
theorem hammingSamplerK_signal (r : ℕ) [NeZero r] (x : Cube r)
    (v : EuclideanSpace ℂ (Fin r)) :
    hammingSamplerK r x (hammingSamplerIsometry r v)=hammingSamplerIsometry r
      (WithLp.toLp 2 (fun i=>(bitSign (x i):ℂ)*v.ofLp i)) := by
  rw [hammingSamplerK_apply,←hammingSamplerUnitary_extends r v,
    LinearIsometryEquiv.symm_apply_apply,hammingSignalUnitary_embedded,hammingSamplerUnitary_extends]

#print axioms hammingSamplerK_signal
end AiMath.Quantum
