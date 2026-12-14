module

public import AiMath.QuantumQueryBackendEmbedding
public import AiMath.QuantumAGZEmbeddingDynamics

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

 theorem queryBackendEmbedding_oracle_symm {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n) (x : Cube n)
    (j : Fin (2^(queryBackendStd D d).m)) :
    queryBackendEmbedding d route
        (((queryBackendStd D d).queryPerm (fun a=>x (route a))).symm j)=
      bitOraclePermutation x (queryBackendEmbedding d route j) := by
  have h := queryBackendEmbedding_oracle d route x
    (((queryBackendStd D d).queryPerm (fun a=>x (route a))).symm j)
  rw [Equiv.apply_symm_apply] at h
  have hh := congrArg (bitOraclePermutation x) h
  rw [agz_bitOracle_involutive] at hh
  exact hh.symm

/-- The basis-level oracle intertwiner preserves the complete quantum state,
including arbitrary superpositions and unused canonical coordinates. -/
theorem queryBackend_embed_oracle {D : Type*} [Fintype D] [Nonempty D]
    {n : ℕ} (d : ℕ) (route : D→Fin n)
    (ψ : Cube n→_root_.QuantumQuery.QubitHilbert (queryBackendStd D d).m) (x : Cube n) :
    bitQueryState canonicalIndex canonicalFlip
      (fun x=>(AiMath.QuantumAGZCompat.extendByZero (queryBackendEmbedding d route) (ψ x)).ofLp) x=
      (AiMath.QuantumAGZCompat.extendByZero (queryBackendEmbedding d route)
        ((queryBackendStd D d).unitary (fun a=>x (route a)) (ψ x))).ofLp := by
  classical
  ext j
  rw [canonical_query_permutation]
  by_cases hj : j∈Set.range (queryBackendEmbedding d route)
  · obtain ⟨p,rfl⟩ := hj
    rw [←queryBackendEmbedding_oracle_symm d route x,
      agz_extend_apply_emb,agz_extend_apply_emb]
    rfl
  · have hnot : bitOraclePermutation x j∉Set.range (queryBackendEmbedding d route) := by
      rintro ⟨p,hp⟩
      apply hj
      refine ⟨((queryBackendStd D d).queryPerm (fun a=>x (route a))) p,?_⟩
      rw [queryBackendEmbedding_oracle,hp,agz_bitOracle_involutive]
    rw [AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hnot,
      AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hj]

#print axioms queryBackend_embed_oracle
end AiMath.Quantum
