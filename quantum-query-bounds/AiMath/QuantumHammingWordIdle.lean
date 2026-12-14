module

public import AiMath.QuantumHammingCanonicalWord
public import AiMath.QuantumHammingPreparationFlags

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- A fixed query cap with identity action on the encoded data. Each slot
uses the plus answer state, so no unknown-oracle control is assumed. -/
theorem canonical_idle_word_exists {n:ℕ} (hn:0<n) {σ:Type*} [Fintype σ] (q:ℕ) :
    ∃P:BitUnitaryWord n σ,P.queries=q ∧
      ∀x v,P.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn v := by
  obtain ⟨A,hA,hAr⟩:=canonical_phase_word_exists (σ:=σ) hn (fun _=>none)
  have hAi (x:Cube n) (v:EuclideanSpace ℂ σ):A.run x (canonicalWordEmbedding hn v)=
      canonicalWordEmbedding hn v := by
    rw [hAr]
    congr 1
    ext i
    simp [optionPhase]
  refine ⟨A.iterateWord q,?_,fun x v=>?_⟩
  · rw [BitUnitaryWord.repeat_queries,hA,Nat.mul_one]
  · rw [BitUnitaryWord.run_repeat]
    induction q with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply',ih,hAi]

/-- Inactive targets pass the fresh flag and set the unused local ancilla
to the same known value as accepted active targets, without changing data. -/
def inactiveFlagSetupEquiv (κ:Type*) : Bool×(Bool×κ)≃Bool×(Bool×κ) where
  toFun p:=(!p.1,(!p.2.1,p.2.2))
  invFun p:=(!p.1,(!p.2.1,p.2.2))
  left_inv p:=by simp
  right_inv p:=by simp

noncomputable def inactiveFlagSetup {κ:Type*} [Fintype κ] :
    EuclideanSpace ℂ (Bool×(Bool×κ))≃ₗᵢ[ℂ]EuclideanSpace ℂ (Bool×(Bool×κ)) :=
  reindexUnitary (inactiveFlagSetupEquiv κ)

 theorem inactiveFlagSetup_initial {κ:Type*} [Fintype κ] (v:EuclideanSpace ℂ κ) :
    inactiveFlagSetup (prodState (ket false) (prodState (ket false) v))=
      prodState (ket true) (prodState (ket true) v) := by
  ext p
  rw [inactiveFlagSetup,reindexUnitary_apply]
  rcases p with ⟨flag,anc,i⟩
  cases flag <;>cases anc <;>simp [inactiveFlagSetupEquiv,prodState_apply,ket_apply]

 theorem inactive_preparation_word_exists (n:ℕ) (hn:0<n) (q:ℕ) :
    ∃P:BitUnitaryWord n (Bool×PreparationPort n),P.queries=q ∧
      ∀x v,P.run x (canonicalWordEmbedding hn (prodState (ket false) (prodState (ket false) v)))=
        canonicalWordEmbedding hn (prodState (ket true) (prodState (ket true) v)) := by
  obtain ⟨A,hA,hAr⟩:=canonical_idle_word_exists (σ:=Bool×PreparationPort n) hn q
  obtain ⟨B,hB,hBr⟩:=canonical_free_word_exists hn (inactiveFlagSetup (κ:=MatchingWalkPort n))
  refine ⟨A.andThen B,?_,fun x v=>?_⟩
  · change A.queries+B.queries=q;omega
  · rw [BitUnitaryWord.run_andThen,hAr,hBr,inactiveFlagSetup_initial]

#print axioms canonical_idle_word_exists
#print axioms inactive_preparation_word_exists
end AiMath.Quantum.Hamming
