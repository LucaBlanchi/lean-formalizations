module

public import AiMath.QuantumSuffixModAddDynamics

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open PaperLib.QueryComplexity Cslib.Quantum

noncomputable def suffixBitUnitary {n m : ℕ} (x : Cube n) :
    EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitOraclePermutation x)

/-- An ordinary finite standard-bit circuit, expressed as its unitary word. -/
noncomputable def suffixCanonicalRun {n m : ℕ}
    (U : ℕ→(EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m)))
    (ψ : EuclideanSpace ℂ (QueryWorkspace n m)) (x : Cube n) :
    ℕ→EuclideanSpace ℂ (QueryWorkspace n m)
  | 0 => U 0 ψ
  | t+1 => U (t+1) (suffixBitUnitary x (suffixCanonicalRun U ψ x t))

/-- Even time slots apply the original free unitary; odd slots perform the
fixed reversible control between the compute and uncompute queries. -/
noncomputable def suffixReadoutSchedule {n m : ℕ} (anchor : Fin n)
    (U : ℕ→(EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m))) (t : ℕ) :
    ValueState (Fin n) (ZMod 2) (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      ValueState (Fin n) (ZMod 2) (QueryWorkspace n m) :=
  if t%2=0 then directSumUnitary (suffixModEmbedding anchor) (U (t/2))
  else suffixStoredUnitary

 theorem suffixReadoutSchedule_even {n m : ℕ} (anchor : Fin n)
    (U : ℕ→(EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m))) (t : ℕ) :
    suffixReadoutSchedule anchor U (2*t)=
      directSumUnitary (suffixModEmbedding anchor) (U t) := by
  have hm : (2*t)%2=0 := by omega
  have hd : (2*t)/2=t := by omega
  simp [suffixReadoutSchedule,hm,hd]

 theorem suffixReadoutSchedule_odd {n m : ℕ} (anchor : Fin n)
    (U : ℕ→(EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m))) (t : ℕ) :
    suffixReadoutSchedule anchor U (2*t+1)=suffixStoredUnitary := by
  have hm : (2*t+1)%2=1 := by omega
  simp [suffixReadoutSchedule,hm]

/-- The suffix compiler preserves the full final state with exactly twice the
original query count. This statement is uniform over all inputs and branches. -/
theorem suffixReadout_run {n m : ℕ} (anchor : Fin n)
    (U : ℕ→(EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m)))
    (ψ : EuclideanSpace ℂ (QueryWorkspace n m)) (x : Cube n) (T : ℕ) :
    runValue (modAddStep 2) (fun t=>(suffixReadoutSchedule anchor U t).toLinearIsometry)
      (AiMath.QuantumAGZCompat.extendByZero (suffixModEmbedding anchor) ψ) x (2*T)=
      AiMath.QuantumAGZCompat.extendByZero (suffixModEmbedding anchor)
        (suffixCanonicalRun U ψ x T) := by
  induction T with
  | zero =>
    change suffixReadoutSchedule anchor U (2*0) _=_
    rw [suffixReadoutSchedule_even,agz_directSumUnitary_extend]
    rfl
  | succ T ih =>
    have he : 2*(T+1)=2*T+1+1 := by omega
    rw [he,runValue_modAddStep_succ,runValue_modAddStep_succ,ih]
    rw [suffixReadoutSchedule_odd]
    have he' : 2*T+1+1=2*(T+1) := by omega
    rw [he',suffixReadoutSchedule_even,suffixMod_two_query_state,
      agz_directSumUnitary_extend]
    rfl

/-- Actual common-layer readout program; there is no success assumption in
this construction. Its execution law is given by `suffixReadout_finalState`. -/
noncomputable def suffixReadoutAlgorithm {n m : ℕ} {X : Type*} (anchor : Fin n)
    (U : ℕ→(EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m)))
    (ψ : EuclideanSpace ℂ (QueryWorkspace n m)) (hψ : ‖ψ‖=1)
    (out : QueryWorkspace n m→X) (T : ℕ) :
    ReadoutAlgorithm n 2 (QueryWorkspace n m) X (2*T) where
  init:=AiMath.QuantumAGZCompat.extendByZero (suffixModEmbedding anchor) ψ
  norm_init:=by rw [LinearIsometry.norm_map,hψ]
  unitary:=suffixReadoutSchedule anchor U
  readout:=fun p=>out p.2.2

 theorem suffixReadout_finalState {n m : ℕ} {X : Type*} (anchor : Fin n)
    (U : ℕ→(EuclideanSpace ℂ (QueryWorkspace n m) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (QueryWorkspace n m)))
    (ψ : EuclideanSpace ℂ (QueryWorkspace n m)) (hψ : ‖ψ‖=1)
    (out : QueryWorkspace n m→X) (T : ℕ) (x : Cube n) :
    (suffixReadoutAlgorithm anchor U ψ hψ out T).finalState x=
      AiMath.QuantumAGZCompat.extendByZero (suffixModEmbedding anchor)
        (suffixCanonicalRun U ψ x T) := suffixReadout_run anchor U ψ x T

#print axioms suffixReadout_run
#print axioms suffixReadout_finalState
end AiMath.Quantum
