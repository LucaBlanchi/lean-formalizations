module

public import AiMath.QuantumHammingSamplerUnitary
public import AiMath.QuantumAGZTaggedPhaseEmbedding
public import AiMath.QuantumAGZGramUnitary

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- A fixed unitary on an encoded finite space extends to a fixed unitary
on the complete ambient space. The equal-Gram theorem supplies the extension. -/
theorem hamming_unitary_lift_isometry {σ κ : Type*} [Fintype σ] [Fintype κ]
    (E : EuclideanSpace ℂ σ→ₗᵢ[ℂ]EuclideanSpace ℂ κ)
    (U : EuclideanSpace ℂ σ≃ₗᵢ[ℂ]EuclideanSpace ℂ σ) :
    ∃ V : EuclideanSpace ℂ κ≃ₗᵢ[ℂ]EuclideanSpace ℂ κ,∀v,V (E v)=E (U v) := by
  classical
  obtain ⟨V,hV⟩ := exists_unitary_of_equal_gram
    (fun p : σ=>E (ket p)) (fun p : σ=>E (U (ket p)))
    (by intro p q; rw [E.inner_map_map,E.inner_map_map,U.inner_map_map])
  refine ⟨V,fun v=>?_⟩
  calc
    _ = V (E (∑p,v.ofLp p •ket p)) := by rw [sum_smul_ket]
    _ = ∑p,v.ofLp p •V (E (ket p)) := by simp only [map_sum,map_smul]
    _ = ∑p,v.ofLp p •E (U (ket p)) := by simp_rw [hV]
    _ = E (U (∑p,v.ofLp p •ket p)) := by simp only [map_sum,map_smul]
    _ = _ := by rw [sum_smul_ket]

 theorem hammingSignal_query_intertwine (r : ℕ) (hr : 0<r) (x : Cube r)
    (v : EuclideanSpace ℂ (HammingSamplerPort r)) :
    modAddOracle 2 x (taggedPhaseEmbedding hr (hammingSamplerSignal r) v)=
      taggedPhaseEmbedding hr (hammingSamplerSignal r) (hammingSignalUnitary r x v) := by
  have hh := taggedPhaseEmbedding_oracle hr (hammingSamplerSignal r) x v.ofLp
  have he : (WithLp.toLp 2 (fun p=>(optionPhase (hammingSamplerSignal r p) x:ℂ)*v.ofLp p))=
      hammingSignalUnitary r x v := by
    ext p
    rw [hammingSignalUnitary_apply]
  rw [he] at hh
  exact hh

/-- A literal implementation of the complete sampler K, on every encoded
state: fixed free gates, one standard binary-oracle call, and no unknown-bias
parameter. The implementing gate V depends only on r, not on x or v. -/
theorem hammingSamplerK_one_query (r : ℕ) (hr : 0<r) :
    letI : NeZero r := ⟨hr.ne'⟩
    ∃ V : ValueState (Fin r) (ZMod 2) (HammingSamplerPort r)≃ₗᵢ[ℂ]
        ValueState (Fin r) (ZMod 2) (HammingSamplerPort r),
      ∀x : Cube r,∀v : EuclideanSpace ℂ (HammingSamplerPort r),
        V (modAddOracle 2 x (V.symm (taggedPhaseEmbedding hr (hammingSamplerSignal r) v)))=
          taggedPhaseEmbedding hr (hammingSamplerSignal r) (hammingSamplerK r x v) := by
  letI : NeZero r := ⟨hr.ne'⟩
  let E := taggedPhaseEmbedding hr (hammingSamplerSignal r)
  obtain ⟨V,hV⟩ := hamming_unitary_lift_isometry E (hammingSamplerUnitary r)
  have hinv (v : EuclideanSpace ℂ (HammingSamplerPort r)) :
      V.symm (E v)=E ((hammingSamplerUnitary r).symm v) := by
    apply V.injective
    rw [V.apply_symm_apply,hV,LinearIsometryEquiv.apply_symm_apply]
  refine ⟨V,fun x v=>?_⟩
  change V (modAddOracle 2 x (V.symm (E v)))=E (hammingSamplerK r x v)
  rw [hinv,hammingSignal_query_intertwine,hV,hammingSamplerK_apply]

#print axioms hammingSamplerK_one_query
end AiMath.Quantum
