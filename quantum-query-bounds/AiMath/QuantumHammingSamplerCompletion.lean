module

public import AiMath.QuantumHammingSamplerIsometry
public import AiMath.QuantumAGZEmbeddingDynamics

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity

noncomputable def hammingSamplerInput (r : ℕ) : Fin r↪HammingSamplerPort r where
  toFun i := some (i,i)
  inj' i j h := (Prod.mk.inj (Option.some.inj h)).1

 theorem hamming_extend_ket {A P : Type*} [Fintype A] [Fintype P]
    [DecidableEq A] [DecidableEq P] (j : A↪P) (a : A) :
    AiMath.QuantumAGZCompat.extendByZero j (ket a)=ket (j a) := by
  ext p
  by_cases hp : p∈Set.range j
  · obtain ⟨b,rfl⟩ := hp
    rw [agz_extend_apply_emb]
    simp only [ket_apply,j.injective.eq_iff]
  · rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hp,ket_apply]
    have he : p≠j a := fun h=>hp ⟨a,h.symm⟩
    simp [he]

/-- The sampler is completed by fixed, input-independent gates on the full
port space. This supplies a true unitary, not a compressed partial isometry. -/
theorem hamming_sampler_unitary_exists (r : ℕ) [NeZero r] :
    ∃ U : EuclideanSpace ℂ (HammingSamplerPort r)≃ₗᵢ[ℂ]EuclideanSpace ℂ (HammingSamplerPort r),
      ∀v : EuclideanSpace ℂ (Fin r),
        U (AiMath.QuantumAGZCompat.extendByZero (hammingSamplerInput r) v)=
          hammingSamplerIsometry r v := by
  classical
  obtain ⟨U,hU⟩ := exists_unitary_extension_of_linearIsometry
    (hammingSamplerInput r) (hammingSamplerIsometry r)
  refine ⟨U,fun v=>?_⟩
  calc
    _ = U (AiMath.QuantumAGZCompat.extendByZero (hammingSamplerInput r)
        (∑i,v.ofLp i •ket i)) := by rw [sum_smul_ket]
    _ = ∑i,v.ofLp i •U (ket (hammingSamplerInput r i)) := by
      simp only [map_sum,map_smul,hamming_extend_ket]
    _ = ∑i,v.ofLp i •hammingSamplerIsometry r (ket i) := by simp_rw [hU]
    _ = hammingSamplerIsometry r (∑i,v.ofLp i •ket i) := by simp only [map_sum,map_smul]
    _ = _ := by rw [sum_smul_ket]

noncomputable def hammingSamplerUnitary (r : ℕ) [NeZero r] :
    EuclideanSpace ℂ (HammingSamplerPort r)≃ₗᵢ[ℂ]EuclideanSpace ℂ (HammingSamplerPort r) :=
  Classical.choose (hamming_sampler_unitary_exists r)

 theorem hammingSamplerUnitary_extends (r : ℕ) [NeZero r] (v : EuclideanSpace ℂ (Fin r)) :
    hammingSamplerUnitary r (AiMath.QuantumAGZCompat.extendByZero (hammingSamplerInput r) v)=
      hammingSamplerIsometry r v := Classical.choose_spec (hamming_sampler_unitary_exists r) v

#print axioms hammingSamplerUnitary_extends
end AiMath.Quantum
