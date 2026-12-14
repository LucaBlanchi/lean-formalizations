module

public import AiMath.QuantumHammingSamplerRouting

@[expose] public section

namespace AiMath.Quantum
open Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- Coherent control of finite unitary gates, including different finite
workspace dimensions. The control label is not measured. -/
noncomputable def hammingFamilyUnitary {ι : Type*} [Fintype ι]
    (σ : ι→Type*) [∀i,Fintype (σ i)]
    (U : ∀i,EuclideanSpace ℂ (σ i)≃ₗᵢ[ℂ]EuclideanSpace ℂ (σ i)) :
    EuclideanSpace ℂ (Sigma σ)≃ₗᵢ[ℂ]EuclideanSpace ℂ (Sigma σ) :=
  (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (i : ι) (_ : σ i)=>ℂ)).trans
    ((LinearIsometryEquiv.piLpCongrRight 2 U).trans
      (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (i : ι) (_ : σ i)=>ℂ)).symm)

 theorem hammingFamilyUnitary_apply {ι : Type*} [Fintype ι]
    (σ : ι→Type*) [∀i,Fintype (σ i)]
    (U : ∀i,EuclideanSpace ℂ (σ i)≃ₗᵢ[ℂ]EuclideanSpace ℂ (σ i))
    (v : EuclideanSpace ℂ (Sigma σ)) (i : ι) (s : σ i) :
    (hammingFamilyUnitary σ U v).ofLp ⟨i,s⟩=
      (U i (WithLp.toLp 2 (fun t=>v.ofLp ⟨i,t⟩))).ofLp s := rfl

/-- Any fixed finite coherent sampler and known routing labels can be
conjugated around exactly one original input-oracle call. This applies to
all matching layers together, and not only to a classical choice of route. -/
theorem hamming_conjugated_phase_one_query (n : ℕ) (hn : 0<n)
    {σ : Type*} [Fintype σ] (label : σ→Option (Fin n))
    (U : EuclideanSpace ℂ σ≃ₗᵢ[ℂ]EuclideanSpace ℂ σ) :
    ∃ V : ValueState (Fin n) (ZMod 2) σ≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) σ,
      ∀x : Cube n,∀v : EuclideanSpace ℂ σ,
        V (modAddOracle 2 x (V.symm (taggedPhaseEmbedding hn label v)))=
          taggedPhaseEmbedding hn label
            (U (WithLp.toLp 2 (fun s=>(optionPhase (label s) x:ℂ)*(U.symm v).ofLp s))) := by
  let E := taggedPhaseEmbedding hn label
  obtain ⟨V,hV⟩ := hamming_unitary_lift_isometry E U
  have hinv (v : EuclideanSpace ℂ σ) : V.symm (E v)=E (U.symm v) := by
    apply V.injective
    rw [V.apply_symm_apply,hV,U.apply_symm_apply]
  refine ⟨V,fun x v=>?_⟩
  change V (modAddOracle 2 x (V.symm (E v)))=_
  rw [hinv]
  rw [taggedPhaseEmbedding_oracle hn label x (U.symm v).ofLp]
  exact hV _

#print axioms hammingFamilyUnitary_apply
#print axioms hamming_conjugated_phase_one_query
end AiMath.Quantum
