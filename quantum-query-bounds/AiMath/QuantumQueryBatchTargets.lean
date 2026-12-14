module

public import AiMath.QuantumQueryBatchEquivalence

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def batchOracleFor (phase : Bool) (n q m : ℕ) (x : Cube n) :
    Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ :=
  if phase then batchPhaseOracle n q m x else batchBitOracle n q m x

noncomputable def batchOutputMass (phase : Bool) {n q m : ℕ}
    (W : Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ)
    (v : BatchWorkspace n q m → ℂ) (x : Cube n) : ℝ :=
  ∑ j,Complex.normSq ((W *ᵥ (batchOracleFor phase n q m x *ᵥ v)) j)

noncomputable def batchWrongProbability (phase : Bool) {n q m : ℕ}
    (f : Cube n → Bool) (G : BinaryInstrument (BatchWorkspace n q m))
    (v : BatchWorkspace n q m → ℂ) (x : Cube n) : ℝ :=
  if f x then batchOutputMass phase G.zero v x else batchOutputMass phase G.one v x

/-- The literal simultaneous-query model. Every initial state is arbitrary
and normalized; all input-independent postprocessing is absorbed into an
arbitrary complete final instrument. No Fourier restriction is assumed.
Inactive indices make the q-register model an at-most-q query budget. -/
def parallelFeasibleErrors (phase : Bool) (n q : ℕ) (f : Cube n → Bool) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ (m : ℕ) (_hm : 0<m) (v : BatchWorkspace n q m → ℂ)
      (_hv : (∑ j,Complex.normSq (v j))=1) (G : BinaryInstrument (BatchWorkspace n q m)),
        ∀ x,batchWrongProbability phase f G v x ≤ e}

def parallelAverageFeasibleErrors (phase : Bool) (n q : ℕ) (f : Cube n → Bool) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ (m : ℕ) (_hm : 0<m) (v : BatchWorkspace n q m → ℂ)
      (_hv : (∑ j,Complex.normSq (v j))=1) (G : BinaryInstrument (BatchWorkspace n q m)),
        (2:ℝ)^(-(n:ℤ))*(∑ x,batchWrongProbability phase f G v x) ≤ e}

noncomputable def parallelError (n q : ℕ) (f : Cube n → Bool) : ℝ :=
  sInf (parallelFeasibleErrors false n q f)

noncomputable def parallelAverageError (n q : ℕ) (f : Cube n → Bool) : ℝ :=
  sInf (parallelAverageFeasibleErrors false n q f)

noncomputable def worstParallelError (n q : ℕ) : ℝ :=
  sSup (Set.range (parallelError n q))

 theorem batchWrong_bit_to_phase (n q m : ℕ) (f : Cube n → Bool)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (w : BatchWorkspace n q m → ℂ) (G' : BinaryInstrument (BatchWorkspace n q m)),
      (∑ j,Complex.normSq (w j))=1 ∧
      ∀ x,batchWrongProbability false f G v x=batchWrongProbability true f G' w x := by
  obtain ⟨w,G',hw,h0,h1⟩ := bit_batch_to_phase_instrument n q m v hv G
  refine ⟨w,G',hw,fun x => ?_⟩
  cases hf : f x with
  | false => simpa [batchWrongProbability,batchOutputMass,batchOracleFor,hf] using h1 x
  | true => simpa [batchWrongProbability,batchOutputMass,batchOracleFor,hf] using h0 x

 theorem batchWrong_phase_to_bit (n q m : ℕ) (f : Cube n → Bool)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (w : BatchWorkspace n q m → ℂ) (G' : BinaryInstrument (BatchWorkspace n q m)),
      (∑ j,Complex.normSq (w j))=1 ∧
      ∀ x,batchWrongProbability true f G v x=batchWrongProbability false f G' w x := by
  obtain ⟨w,G',hw,h0,h1⟩ := phase_batch_to_bit_instrument n q m v hv G
  refine ⟨w,G',hw,fun x => ?_⟩
  cases hf : f x with
  | false => simpa [batchWrongProbability,batchOutputMass,batchOracleFor,hf] using h1 x
  | true => simpa [batchWrongProbability,batchOutputMass,batchOracleFor,hf] using h0 x

/-- The two models have exactly the same attainable worst-input errors. -/
theorem parallelFeasibleErrors_bit_eq_phase (n q : ℕ) (f : Cube n → Bool) :
    parallelFeasibleErrors false n q f=parallelFeasibleErrors true n q f := by
  ext e
  constructor
  · rintro ⟨he,m,hm,v,hv,G,herr⟩
    obtain ⟨w,G',hw,hh⟩ := batchWrong_bit_to_phase n q m f v hv G
    exact ⟨he,m,hm,w,hw,G',fun x => (hh x) ▸ herr x⟩
  · rintro ⟨he,m,hm,v,hv,G,herr⟩
    obtain ⟨w,G',hw,hh⟩ := batchWrong_phase_to_bit n q m f v hv G
    exact ⟨he,m,hm,w,hw,G',fun x => (hh x) ▸ herr x⟩

 theorem parallelAverageFeasibleErrors_bit_eq_phase (n q : ℕ) (f : Cube n → Bool) :
    parallelAverageFeasibleErrors false n q f=parallelAverageFeasibleErrors true n q f := by
  ext e
  constructor
  · rintro ⟨he,m,hm,v,hv,G,herr⟩
    obtain ⟨w,G',hw,hh⟩ := batchWrong_bit_to_phase n q m f v hv G
    refine ⟨he,m,hm,w,hw,G',?_⟩
    simpa only [hh] using herr
  · rintro ⟨he,m,hm,v,hv,G,herr⟩
    obtain ⟨w,G',hw,hh⟩ := batchWrong_phase_to_bit n q m f v hv G
    refine ⟨he,m,hm,w,hw,G',?_⟩
    simpa only [hh] using herr

#print axioms parallelFeasibleErrors_bit_eq_phase
#print axioms parallelAverageFeasibleErrors_bit_eq_phase
end AiMath.Quantum
