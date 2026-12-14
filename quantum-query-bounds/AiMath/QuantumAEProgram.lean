module

public import AiMath.QuantumAEConjugate
public import AiMath.QuantumSuffixReadoutMass

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Papers.arxiv_2608_00741 PaperLib.QueryComplexity
attribute [local instance] Classical.propDecidable

noncomputable def aeCountingOracle {n : ℕ}
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool))
    (x : Cube n) := (H.trans (countBitUnitary x)).trans H.symm

/-- The oracle-independent unitary word obtained by absorbing the known
conjugating gates into the QAE circuit's inter-query gates. -/
noncomputable def aeProgramSchedule {n : ℕ} {W : Type*} [Fintype W]
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool))
    (C : QuantumOracleCircuit (Fin n×Bool) W) (t : ℕ) :
    EuclideanSpace ℂ ((Fin n×Bool)×OracleMode×W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n×Bool)×OracleMode×W) :=
  if t=0 then
    if ht:t<C.queries then (C.step ⟨t,ht⟩).trans (aeKnownUnitary H) else C.final
  else if ht:t<C.queries then
    ((aeKnownUnitary H.symm).trans (C.step ⟨t,ht⟩)).trans (aeKnownUnitary H)
  else (aeKnownUnitary H.symm).trans C.final

noncomputable def aeCanonicalSchedule {n : ℕ} {W : Type*} [Fintype W]
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool))
    (C : QuantumOracleCircuit (Fin n×Bool) W) (t : ℕ) :=
  directSumUnitary (countOracleEmbedding W) (aeProgramSchedule H C t)

 theorem ae_conjugate_state {n : ℕ} {W : Type*} [Fintype W]
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool))
    (x : Cube n) (ψ : EuclideanSpace ℂ ((Fin n×Bool)×OracleMode×W)) :
    aeKnownUnitary H.symm (oracleCall (countBitUnitary x) (aeKnownUnitary H ψ))=
      oracleCall (aeCountingOracle H x) ψ := by
  rw [aeCountingOracle,ae_oracleCall_conjugate]
  rfl

/-- Execution identity for every prefix, including the zero-query case. -/
theorem aeCanonicalRun_prefix {n : ℕ} {W : Type*} [Fintype W]
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool))
    (C : QuantumOracleCircuit (Fin n×Bool) W) (x : Cube n)
    (T : ℕ) (hT : T≤C.queries) :
    suffixCanonicalRun (aeCanonicalSchedule H C)
      (AiMath.QuantumAGZCompat.extendByZero (countOracleEmbedding W) C.init) x T=
      AiMath.QuantumAGZCompat.extendByZero (countOracleEmbedding W)
        (if ht:T<C.queries then aeKnownUnitary H
          (C.step ⟨T,ht⟩ (C.runPrefix (aeCountingOracle H x) T hT))
         else C.final (C.runPrefix (aeCountingOracle H x) T hT)) := by
  induction T with
  | zero =>
    change directSumUnitary _ (aeProgramSchedule H C 0) _=_
    rw [agz_directSumUnitary_extend]
    by_cases h : 0<C.queries <;>
      simp [aeProgramSchedule,h,QuantumOracleCircuit.runPrefix,
        LinearIsometryEquiv.trans_apply]
  | succ T ih =>
    have ht : T<C.queries := by omega
    change directSumUnitary _ (aeProgramSchedule H C (T+1))
      (suffixBitUnitary x (suffixCanonicalRun _ _ x T))=_
    rw [ih (by omega)]
    simp only [ht,dite_true]
    rw [ae_bit_oracle_embed,agz_directSumUnitary_extend]
    have hn : T+1≠0 := by omega
    by_cases hnext : T+1<C.queries
    · simp only [aeProgramSchedule,hn,ite_false,hnext,dite_true,
        LinearIsometryEquiv.trans_apply]
      rw [ae_conjugate_state,QuantumOracleCircuit.runPrefix_succ]
    · simp only [aeProgramSchedule,hn,ite_false,hnext,dite_false,
        LinearIsometryEquiv.trans_apply]
      rw [ae_conjugate_state,QuantumOracleCircuit.runPrefix_succ]

 theorem aeCanonicalRun_final {n : ℕ} {W : Type*} [Fintype W]
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool))
    (C : QuantumOracleCircuit (Fin n×Bool) W) (x : Cube n) :
    suffixCanonicalRun (aeCanonicalSchedule H C)
      (AiMath.QuantumAGZCompat.extendByZero (countOracleEmbedding W) C.init) x C.queries=
      AiMath.QuantumAGZCompat.extendByZero (countOracleEmbedding W)
        (C.run (aeCountingOracle H x)) := by
  rw [aeCanonicalRun_prefix H C x C.queries le_rfl]
  simp only [lt_self_iff_false,dite_false,QuantumOracleCircuit.run]

/-- An actual QAE oracle circuit becomes the same common-layer readout
program as capped recovery, with fixed budget twice the QAE query count.
Every output event has exactly its original Born mass. -/
theorem ae_readout_exists {n : ℕ} {W X : Type*} [Fintype W] [Inhabited X]
    (anchor : Fin n)
    (H : EuclideanSpace ℂ (Fin n×Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n×Bool))
    (C : QuantumOracleCircuit (Fin n×Bool) W)
    (out : ((Fin n×Bool)×OracleMode×W)→X) :
    ∃ B : ReadoutAlgorithm n 2
        (QueryWorkspace n (Fintype.card (CountOracleTag n W)+1)) X (2*C.queries),
      ∀x (E : Set X),
      (∑p,if B.readout p∈E then Complex.normSq ((B.finalState x).ofLp p) else 0)=
        ∑z,if out z∈E then Complex.normSq ((C.run (aeCountingOracle H x)).ofLp z) else 0 := by
  classical
  let j := countOracleEmbedding (n:=n) W
  let v := AiMath.QuantumAGZCompat.extendByZero j C.init
  have hv : ‖v‖=1 := by rw [LinearIsometry.norm_map,C.init_norm]
  let out' := Function.extend j out (fun _=>default)
  let B := suffixReadoutAlgorithm anchor (aeCanonicalSchedule H C) v hv out' C.queries
  refine ⟨B,?_⟩
  intro x E
  calc
    _ = ∑p,if out' p∈E then Complex.normSq
        ((suffixCanonicalRun (aeCanonicalSchedule H C) v x C.queries).ofLp p) else 0 :=
      suffixReadout_event_mass anchor _ v hv out' C.queries x E
    _ = _ := by
      rw [aeCanonicalRun_final]
      exact suffix_extend_event_mass j out out'
        (fun z=>j.injective.extend_apply out (fun _=>default) z) _ E

#print axioms aeCanonicalRun_final
#print axioms ae_readout_exists
end AiMath.Quantum
