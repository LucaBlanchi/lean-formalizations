module

public import AiMath.QuantumQueryBatchAverage
public import AiMath.QuantumQueryTargets
public import AiMath.QuantumQueryPhysicalInterrogation
public import AiMath.QuantumQueryAncillaInstrument
public import AiMath.QuantumQueryInstrumentReindex

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

/-- Every literal simultaneous phase batch is reproduced by q sequential
standard bit queries. Arbitrary ancillary amplitudes and both measurement
outcomes are preserved exactly. -/
theorem phase_batch_sequential_realization (n q m : ℕ) (hm : 0<m)
    (v : BatchWorkspace n q m→ℂ) (hv : (∑j,Complex.normSq (v j))=1)
    (G : BinaryInstrument (BatchWorkspace n q m)) :
    ∃ (M : ℕ) (_hM : 0<M) (ψ : Cube n→QueryWorkspace n M→ℂ)
      (_hψ : PhysicalBitCircuit n M q ψ) (H : BinaryInstrument (QueryWorkspace n M)),
      ∀x,acceptance H.zero ψ x=batchOutputMass true G.zero v x ∧
        acceptance H.one ψ x=batchOutputMass true G.one v x := by
  let Ω:=BatchWorkspace n q m
  let M:=Fintype.card Ω
  let e : Fin M≃Ω:=(Fintype.equivFin Ω).symm
  let w : Fin M→ℂ:=v ∘e
  have hw : (∑a,Complex.normSq (w a))=1 := by
    dsimp [w]
    rw [e.sum_comp (fun j : Ω=>Complex.normSq (v j))]
    exact hv
  let schedule : ℕ→Fin M→Option (Fin n):=fun r a=>
    subsetSchedule (batchFrequency (e a).2.2 (e a).1) r
  let u :=scheduledAncilla schedule w q
  have hu (x : Cube n) : u x=(batchPhaseOracle n q m x*ᵥv) ∘e := by
    funext a
    rw [Function.comp_apply,batchPhaseOracle_action]
    change (∏r∈Finset.range q,(optionPhase
      (subsetSchedule (batchFrequency (e a).2.2 (e a).1) r) x:ℂ))*v (e a)=_
    rw [←Complex.ofReal_prod,subsetSchedule_phase _ (batchFrequency_card_le _ _)]
  let ψ : Cube n→QueryWorkspace n M→ℂ:=fun x=>phaseLift (n:=n) (u x)
  have hψ : PhysicalBitCircuit n M q ψ:=scheduledAncilla_physical schedule w hw q
  let H : BinaryInstrument (QueryWorkspace n M):=(G.reindex e).ancillaLift
  have hp (W : Matrix Ω Ω ℂ) (x : Cube n) :
      acceptance (ancillaMatrix (n:=n) (W.submatrix e e)) ψ x=
        batchOutputMass true W v x := by
    rw [ancillaLift_acceptance,hu]
    rw [reindex_measurement_mass W e]
    rfl
  have hM : 0<M := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨(fun _=>false,(⟨0,hm⟩,fun _=>none))⟩
  exact ⟨M,hM,ψ,hψ,H,fun x=>⟨hp G.zero x,hp G.one x⟩⟩

/-- The actual feasible-error sets satisfy the expected model inclusion. -/
theorem parallelFeasibleErrors_subset_quantum (n q : ℕ) (f : Cube n→Bool) :
    parallelFeasibleErrors false n q f⊆quantumFeasibleErrors n q f := by
  rw [parallelFeasibleErrors_bit_eq_phase]
  rintro ε ⟨he,m,hm,v,hv,G,herr⟩
  obtain ⟨M,hM,ψ,hψ,H,hp⟩:=phase_batch_sequential_realization n q m hm v hv G
  refine ⟨he,M,q,hM,le_rfl,ψ,hψ,H,fun x=>?_⟩
  have hh:=herr x
  cases hx : f x with
  | false=>
    simp only [batchWrongProbability,hx,Bool.false_eq_true,ite_false] at hh ⊢
    rw [(hp x).2]
    exact hh
  | true=>
    simp only [batchWrongProbability,hx,ite_true] at hh ⊢
    rw [(hp x).1]
    exact hh

 theorem quantumError_le_parallelError (n q : ℕ) (f : Cube n→Bool) :
    quantumError n q f≤parallelError n q f := by
  apply le_csInf (parallelFeasibleErrors_nonempty n q f)
  intro ε he
  exact csInf_le (quantumFeasibleErrors_bddBelow n q f)
    (parallelFeasibleErrors_subset_quantum n q f he)

#print axioms quantumError_le_parallelError
end AiMath.Quantum
