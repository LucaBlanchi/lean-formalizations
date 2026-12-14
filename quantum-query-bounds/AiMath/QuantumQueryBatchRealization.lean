module

public import AiMath.QuantumQueryBatchCode
public import AiMath.QuantumQueryBatchCanonicalization
public import AiMath.QuantumIsometryExtension
public import AiMath.QuantumQueryRealPOVM

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

/-- Every real canonical weighted character algorithm is realized by a literal
simultaneous bit batch. This proves the converse of the grouping reduction,
including arbitrary canonical effects and zero weights. -/
theorem canonical_parallel_measurement_realized (n q : ℕ)
    (u : RetainedFourier n q → ℝ) (hu : (∑ S,(u S)^2)=1)
    (E : Matrix (RetainedFourier n q) (RetainedFourier n q) ℝ)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    ∃ (m : ℕ) (_hm : 0<m) (v : BatchWorkspace n q m → ℂ)
      (_hv : (∑ j,Complex.normSq (v j))=1) (G : BinaryInstrument (BatchWorkspace n q m)),
        ∀ x,batchOutputMass false G.zero v x=canonicalParallelAcceptance q E u x := by
  let J := canonicalBatchEmbedding n q
  have hJ : Jᴴ*J=1 := canonicalBatchEmbedding_isometry n q
  let Ec := E.map Complex.ofReal
  have hEcP : Ec.PosSemidef := real_psd_complex E hE
  have hEcC : (1-Ec).PosSemidef := by
    have he : (1 : Matrix (RetainedFourier n q) (RetainedFourier n q) ℂ)-Ec =
        (1-E).map Complex.ofReal := by
      ext i j
      by_cases h : i=j <;> simp [Ec,Matrix.one_apply,h]
    rw [he]
    exact real_psd_complex (1-E) hEc
  let K := J*Ec*Jᴴ
  have hK := isometry_effect_binary J hJ Ec hEcP hEcC
  obtain ⟨G,hG1,hG0⟩ := binaryInstrument_of_povm K hK.1 hK.2
  let Gswap : BinaryInstrument (BatchWorkspace n q (CanonicalBatchDimension n q)) :=
    ⟨G.one,G.zero,by rw [add_comm,G.complete]⟩
  let v0 := J *ᵥ (fun S : RetainedFourier n q => (u S : ℂ))
  have hv0 : (∑ j,Complex.normSq (v0 j))=1 := by
    rw [isometry_normSq_sum J hJ]
    simpa only [Complex.normSq_ofReal,pow_two] using hu
  have hprob (x : Cube n) : batchOutputMass true Gswap.zero v0 x=canonicalParallelAcceptance q E u x := by
    let y : RetainedFourier n q → ℂ := fun S => (canonicalParallelState q u x S : ℂ)
    have hs : batchPhaseOracle n q (CanonicalBatchDimension n q) x *ᵥ v0=J *ᵥ y := by
      simpa only [v0,J,y,canonicalParallelState,Complex.ofReal_mul] using canonicalBatchEmbedding_state n q u x
    have hb := congrArg Complex.re (normSq_sum_gram G.one
      (batchPhaseOracle n q (CanonicalBatchDimension n q) x *ᵥ v0))
    simp only [Complex.ofReal_re] at hb
    rw [hG1,hs,isometry_effect_Born J hJ Ec] at hb
    change (∑ j,Complex.normSq ((G.one *ᵥ (batchPhaseOracle n q (CanonicalBatchDimension n q) x *ᵥ v0)) j))=_
    rw [hs]
    calc
      _ = (star y ⬝ᵥ (Ec *ᵥ y)).re := hb
      _ = _ := by
        have hr : realEffect Ec=E := by ext i j; rfl
        have hh := (realEffect_quadratic Ec (canonicalParallelState q u x)).symm
        rw [hr] at hh
        exact hh
  obtain ⟨v,Gbit,hv,h0,h1⟩ := phase_batch_to_bit_instrument n q (CanonicalBatchDimension n q) v0 hv0 Gswap
  have hn : Nonempty (BatchFrequencyIndex n q) := ⟨⟨∅,by simp [cutoff]⟩⟩
  have hm : 0<CanonicalBatchDimension n q := Fintype.card_pos_iff.mpr hn
  refine ⟨CanonicalBatchDimension n q,hm,v,hv,Gbit,fun x => ?_⟩
  exact (h0 x).symm.trans (hprob x)

#print axioms canonical_parallel_measurement_realized
end AiMath.Quantum
