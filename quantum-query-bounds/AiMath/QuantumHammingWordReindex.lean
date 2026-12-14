module

public import AiMath.QuantumHammingCanonicalWord

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- A known change of the workspace basis leaves the input and answer
registers unchanged. -/
def wordRegisterEquiv {n : ℕ} {σ σ' : Type*} (e : σ≃σ') :
    (Fin n×ZMod 2×σ)≃(Fin n×ZMod 2×σ') :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) e)

noncomputable def wordRegisterReindex {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (e : σ≃σ') : ValueState (Fin n) (ZMod 2) σ≃ₗᵢ[ℂ]ValueState (Fin n) (ZMod 2) σ' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (wordRegisterEquiv e)

noncomputable def wordDataReindex {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (e : σ≃σ') : EuclideanSpace ℂ σ≃ₗᵢ[ℂ]EuclideanSpace ℂ σ' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e

 theorem wordRegisterReindex_apply {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (e : σ≃σ') (v : ValueState (Fin n) (ZMod 2) σ) (a : Fin n) (z : ZMod 2) (s : σ') :
    (wordRegisterReindex e v).ofLp (a,z,s)=v.ofLp (a,z,e.symm s) := rfl

/-- This is an ordinary oracle call, with the same query index and answer
bit. Reindexing introduces no simulated or controlled extra oracle. -/
theorem wordRegisterReindex_oracle {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (e : σ≃σ') (x : Cube n) (v : ValueState (Fin n) (ZMod 2) σ) :
    modAddOracle 2 x (wordRegisterReindex e v)=wordRegisterReindex e (modAddOracle 2 x v) := by
  ext ⟨a,z,s⟩
  rw [modAddOracle_apply,wordRegisterReindex_apply,wordRegisterReindex_apply,modAddOracle_apply]

namespace BitUnitaryWord

noncomputable def reindex {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (P : BitUnitaryWord n σ) (e : σ≃σ') : BitUnitaryWord n σ' where
  queries:=P.queries
  gate t:=((wordRegisterReindex e).symm.trans (P.gate t)).trans (wordRegisterReindex e)

 theorem reindex_queries {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (P : BitUnitaryWord n σ) (e : σ≃σ') : (P.reindex e).queries=P.queries := rfl

 theorem reindex_runValue {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (P : BitUnitaryWord n σ) (e : σ≃σ') (x : Cube n)
    (v : ValueState (Fin n) (ZMod 2) σ) (t : ℕ) :
    runValue (modAddStep 2) (fun s=>((P.reindex e).gate s).toLinearIsometry)
        (wordRegisterReindex e v) x t=
      wordRegisterReindex e
        (runValue (modAddStep 2) (fun s=>(P.gate s).toLinearIsometry) v x t) := by
  induction t with
  | zero=>
    rw [runValue_modAddStep_zero,runValue_modAddStep_zero]
    simp only [reindex,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]
  | succ t ih=>
    rw [runValue_modAddStep_succ,runValue_modAddStep_succ,ih,wordRegisterReindex_oracle]
    simp only [reindex,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply]

 theorem run_reindex {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (P : BitUnitaryWord n σ) (e : σ≃σ') (x : Cube n)
    (v : ValueState (Fin n) (ZMod 2) σ) :
    (P.reindex e).run x (wordRegisterReindex e v)=wordRegisterReindex e (P.run x v) :=
  reindex_runValue P e x v P.queries

end BitUnitaryWord

 theorem wordRegisterReindex_canonical {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (hn : 0<n) (e : σ≃σ') (v : EuclideanSpace ℂ σ) :
    wordRegisterReindex e (canonicalWordEmbedding hn v)=
      canonicalWordEmbedding hn (wordDataReindex e v) := by
  ext ⟨a,z,s⟩
  rfl

/-- The logical target is used only to describe correctness. Workspace
reindexing itself depends solely on the known equivalence e. -/
theorem word_reindex_canonical {n : ℕ} {σ σ' : Type*} [Fintype σ] [Fintype σ']
    (hn : 0<n) (P : BitUnitaryWord n σ) (e : σ≃σ')
    (F : Cube n→EuclideanSpace ℂ σ→EuclideanSpace ℂ σ)
    (hP : ∀x v,P.run x (canonicalWordEmbedding hn v)=canonicalWordEmbedding hn (F x v))
    (x : Cube n) (v : EuclideanSpace ℂ σ) :
    (P.reindex e).run x (canonicalWordEmbedding hn (wordDataReindex e v))=
      canonicalWordEmbedding hn (wordDataReindex e (F x v)) := by
  rw [←wordRegisterReindex_canonical,BitUnitaryWord.run_reindex,hP,
    wordRegisterReindex_canonical]

#print axioms BitUnitaryWord.run_reindex
#print axioms word_reindex_canonical
end AiMath.Quantum.Hamming
