module

public import AiMath.QuantumHammingUnitaryWord
public import AiMath.QuantumHammingControlledQuery

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- The fixed data encoding. It does not depend on the input or on the
routing used by a particular query. -/
noncomputable def canonicalWordEmbedding {n : ℕ} {σ : Type*} [Fintype σ]
    (hn : 0<n) : EuclideanSpace ℂ σ→ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) σ :=
  taggedPhaseEmbedding hn (fun _=>none)

/-- Two known encodings of the same finite data register can be interchanged
by a fixed ambient unitary. This gate is chosen before the input is supplied. -/
theorem word_reencode_exists {σ κ : Type*} [Fintype σ] [Fintype κ]
    (E F : EuclideanSpace ℂ σ→ₗᵢ[ℂ]EuclideanSpace ℂ κ) :
    ∃ V : EuclideanSpace ℂ κ≃ₗᵢ[ℂ]EuclideanSpace ℂ κ,∀v,V (E v)=F v := by
  classical
  obtain ⟨V,hV⟩ := exists_unitary_of_equal_gram
    (fun p : σ=>E (ket p)) (fun p : σ=>F (ket p))
    (by intro p q; rw [E.inner_map_map,F.inner_map_map])
  refine ⟨V,fun v=>?_⟩
  calc
    _ = V (E (∑p,v.ofLp p •ket p)) := by rw [sum_smul_ket]
    _ = ∑p,v.ofLp p •V (E (ket p)) := by simp only [map_sum,map_smul]
    _ = ∑p,v.ofLp p •F (ket p) := by simp_rw [hV]
    _ = F (∑p,v.ofLp p •ket p) := by simp only [map_sum,map_smul]
    _ = _ := by rw [sum_smul_ket]

 theorem canonical_free_word_exists {n : ℕ} {σ : Type*} [Fintype σ] (hn : 0<n)
    (U : EuclideanSpace ℂ σ≃ₗᵢ[ℂ]EuclideanSpace ℂ σ) :
    ∃ P : BitUnitaryWord n σ,P.queries=0 ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn (U v) := by
  obtain ⟨V,hV⟩ := hamming_unitary_lift_isometry (canonicalWordEmbedding hn) U
  refine ⟨BitUnitaryWord.free V,rfl,fun x v=>?_⟩
  rw [BitUnitaryWord.run_free,hV]

/-- Arbitrary known coherent routing, including inactive branches, costs
exactly one ordinary bit query and returns to the fixed data encoding. -/
 theorem canonical_phase_word_exists {n : ℕ} {σ : Type*} [Fintype σ] (hn : 0<n)
    (label : σ→Option (Fin n)) :
    ∃ P : BitUnitaryWord n σ,P.queries=1 ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn
        (WithLp.toLp 2 (fun s=>(optionPhase (label s) x:ℂ)*v.ofLp s)) := by
  let E:=canonicalWordEmbedding (σ:=σ) hn
  let F:=taggedPhaseEmbedding hn label
  obtain ⟨V,hV⟩ :=word_reencode_exists E F
  refine ⟨BitUnitaryWord.query V V.symm,rfl,fun x v=>?_⟩
  rw [BitUnitaryWord.run_query]
  change V.symm (modAddOracle 2 x (V (E v)))=E _
  rw [hV,taggedPhaseEmbedding_oracle hn label x v.ofLp]
  apply V.injective
  rw [V.apply_symm_apply,hV]

/-- A fixed unitary conjugation of the routed phase oracle, on every data
state and all input strings. There are no assumptions about a special packet
or a successful branch. -/
 theorem canonical_conjugated_word_exists {n : ℕ} {σ : Type*} [Fintype σ] (hn : 0<n)
    (label : σ→Option (Fin n))
    (U : EuclideanSpace ℂ σ≃ₗᵢ[ℂ]EuclideanSpace ℂ σ) :
    ∃ P : BitUnitaryWord n σ,P.queries=1 ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn
        (U (WithLp.toLp 2 (fun s=>(optionPhase (label s) x:ℂ)*(U.symm v).ofLp s))) := by
  obtain ⟨A,hA,hAr⟩ :=canonical_free_word_exists hn U.symm
  obtain ⟨B,hB,hBr⟩ :=canonical_phase_word_exists hn label
  obtain ⟨C,hC,hCr⟩ :=canonical_free_word_exists hn U
  refine ⟨(A.andThen B).andThen C,?_,fun x v=>?_⟩
  · change A.queries+B.queries+C.queries=1
    omega
  · rw [BitUnitaryWord.run_andThen,BitUnitaryWord.run_andThen,hAr,hBr,hCr]

#print axioms word_reencode_exists
#print axioms canonical_conjugated_word_exists
end AiMath.Quantum.Hamming
