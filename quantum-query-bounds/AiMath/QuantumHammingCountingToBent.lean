module

public import AiMath.QuantumHammingReadoutMass
public import AiMath.QuantumHammingMatchingColors
public import AiMath.QuantumHammingParameterAsymptotic
public import AiMath.QuantumHammingAsymptotic

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity AiMath.Quantum.Hamming
open Filter
attribute [local instance] Classical.propDecidable

 theorem trueBitCount_eq_colorSet {n : ℕ} (x : Cube n) :
    OdlyzkoPoonen.trueBitCount x=(colorSet x true).card := rfl

/-- An actual count readout can be postprocessed to the precise bent function
in the manuscript, with no new queries and no additional error. The existence
of the count program remains an explicit premise. -/
theorem symmetricBent_quantumError_le_count_readout {n T : ℕ} {W : Type}
    [Fintype W] (A : ReadoutAlgorithm n 2 W ℕ T) {ε : ℝ} (hε : 0≤ε)
    (herr : ∀x,readoutMass A x (fun y=>y≠(colorSet x true).card)≤ε) :
    quantumError n T (symmetricBentFunction n)≤ε := by
  let target : Cube n→ℕ :=fun x=>(colorSet x true).card
  let g : ℕ→Bool :=fun k=>decide ((Nat.choose k 2:ZMod 2)≠0)
  have heq : g∘target=symmetricBentFunction n := by
    funext x
    rw [symmetricBentFunction,trueBitCount_eq_colorSet]
    rfl
  rw [←heq]
  apply quantumError_le_postprocessed_readout A target g hε
  intro x
  convert herr x using 1
  unfold readoutWrongMass readoutMass
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h:A.readout p=(colorSet x true).card <;>simp [target,h]

 theorem symmetricBent_quantumError_le_count_budget {n T : ℕ} {W : Type}
    [Fintype W] (A : ReadoutAlgorithm n 2 W ℕ T) {C B ε : ℝ} (hε : 0≤ε)
    (hT : T≤Nat.ceil ((n:ℝ)/2+C*cubeScale n+B))
    (herr : ∀x,readoutMass A x (fun y=>y≠(colorSet x true).card)≤ε) :
    quantumError n (Nat.ceil ((n:ℝ)/2+C*cubeScale n+B)) (symmetricBentFunction n)≤ε :=
  (quantumError_antitone n (symmetricBentFunction n) hT).trans
    (symmetricBent_quantumError_le_count_readout A hε herr)

/-- This final semantic bridge is conditional on actual all-input counting
programs. It does not supply their construction or prove the adaptive
Hamming-weight bound on its own. -/
theorem symmetricBent_fixed_upper_of_counting
    (hcount : ∀ε:ℝ,0<ε→ε<1/2→∃C B:ℝ,0≤C ∧ 0≤B ∧
      ∀ᶠ n:ℕ in atTop,∃ (W : Type) (_ : Fintype W) (T : ℕ)
        (A : ReadoutAlgorithm n 2 W ℕ T),
        T≤Nat.ceil ((n:ℝ)/2+C*cubeScale n+B) ∧
        ∀x,readoutMass A x (fun y=>y≠(colorSet x true).card)≤ε) :
    FixedErrorCubeRootUpperBound symmetricBentFunction := by
  intro ε hε hεhalf
  obtain ⟨C,B,hC,hB,hprogram⟩:=hcount ε hε hεhalf
  refine ⟨C,B,hC,hB,?_⟩
  filter_upwards [hprogram] with n hn
  obtain ⟨W,hW,T,A,hT,hA⟩:=hn
  letI : Fintype W :=hW
  simpa only [cubeScale] using symmetricBent_quantumError_le_count_budget A hε.le hT hA

#print axioms symmetricBent_quantumError_le_count_readout
#print axioms symmetricBent_quantumError_le_count_budget
#print axioms symmetricBent_fixed_upper_of_counting
end AiMath.Quantum
