module

public import AiMath.QuantumQueryBatchTargets
public import AiMath.QuantumCanonicalPOVM
public import AiMath.QuantumParallelFourierBias

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

/-- Every literal phase-batch algorithm has exactly the probabilities of a
real canonical weighted character state and a valid real binary effect. The
orthogonal vectors are derived by grouping the actual query basis. -/
theorem phase_batch_canonical_measurement (n q m : ℕ)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (u : RetainedFourier n q → ℝ)
      (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ),
      (∀ S,0≤u S) ∧ (∑ S,(u S)^2)=1 ∧ E.PosSemidef ∧ (1-E).PosSemidef ∧
      ∀ x,batchOutputMass true G.zero v x = canonicalParallelAcceptance q E u x := by
  let index : BatchWorkspace n q m → Fin q → Option (Fin n) := fun j => j.2.2
  let answer : BatchWorkspace n q m → Cube q := fun j => j.1
  let V : Matrix (BatchWorkspace n q m) (RetainedFourier n q) ℂ :=
    fun j S => batchCoefficient index answer v S.1 j
  have horth : ∀ S T,S≠T → ∑ j,star (V j S)*V j T=0 := by
    intro S T hST
    apply batchCoefficient_orthogonal index answer v S.1 T.1
    exact fun h => hST (Subtype.ext h)
  have hmass : (∑ S,∑ j,Complex.normSq (V j S))=1 :=
    (batchCoefficient_total_mass index answer v).trans hv
  let E0 : Matrix (BatchWorkspace n q m) (BatchWorkspace n q m) ℂ := G.zeroᴴ*G.zero
  have hE0 : E0.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hE0c : (1-E0).PosSemidef := by
    have he : 1-E0=G.oneᴴ*G.one := by
      dsimp [E0]
      calc
        _ = (G.zeroᴴ*G.zero+G.oneᴴ*G.one)-G.zeroᴴ*G.zero := by rw [G.complete]
        _ = _ := by abel
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  obtain ⟨u,E,hu,hunit,hE,hEc,hprob⟩ := canonical_real_measurement V horth hmass E0 hE0 hE0c
  refine ⟨u,E,hu,hunit,hE,hEc,fun x => ?_⟩
  have hx : V *ᵥ (fun S : RetainedFourier n q => (walsh S.1 x : ℂ)) =
      batchPhaseOracle n q m x *ᵥ v := by
    ext j
    rw [batchPhaseOracle_action]
    change (∑ S : RetainedFourier n q,V j S*(walsh S.1 x : ℂ)) = _
    have he := batch_state_character_expansion index answer v x j
    simpa only [V,mul_comm] using he
  have hp := hprob (fun S => walsh S.1 x)
  rw [hx] at hp
  have hb := congrArg Complex.re (normSq_sum_gram G.zero (batchPhaseOracle n q m x *ᵥ v))
  simp only [Complex.ofReal_re] at hb
  change batchOutputMass true G.zero v x = _
  calc
    _ = (star (batchPhaseOracle n q m x *ᵥ v) ⬝ᵥ
      (E0 *ᵥ (batchPhaseOracle n q m x *ᵥ v))).re := hb
    _ = _ := hp

/-- The same canonical representation for every literal simultaneous bit
batch, including arbitrary complex initial states and arbitrary final POVMs. -/
theorem bit_batch_canonical_measurement (n q m : ℕ)
    (v : BatchWorkspace n q m → ℂ) (hv : (∑ j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (u : RetainedFourier n q → ℝ)
      (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ),
      (∀ S,0≤u S) ∧ (∑ S,(u S)^2)=1 ∧ E.PosSemidef ∧ (1-E).PosSemidef ∧
      ∀ x,batchOutputMass false G.zero v x = canonicalParallelAcceptance q E u x := by
  obtain ⟨w,G',hw,h0,h1⟩ := bit_batch_to_phase_instrument n q m v hv G
  obtain ⟨u,E,hu,hunit,hE,hEc,hp⟩ := phase_batch_canonical_measurement n q m w hw G'
  refine ⟨u,E,hu,hunit,hE,hEc,fun x => ?_⟩
  exact (h0 x).trans (hp x)

#print axioms bit_batch_canonical_measurement
end AiMath.Quantum
