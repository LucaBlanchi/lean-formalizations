module

public import AiMath.QuantumQueryBatchSequential
public import AiMath.QuantumQueryTheorem2Bounds
public import AiMath.QuantumRestrictedSOS

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators

 theorem physical_acceptance_mem_sos {n m r q : ℕ} (hr : r≤q)
    {ψ : Cube n→QueryWorkspace n m→ℂ} (hψ : PhysicalBitCircuit n m r ψ)
    (W : Matrix (QueryWorkspace n m) (QueryWorkspace n m) ℂ) :
    isSOS (LinearMap.range (cutoffMatrix n q).mulVecLin) (acceptance W ψ) := by
  obtain ⟨a,ha,he⟩:=hψ.toBitCircuit.acceptance_sos W
  let e:Fin (Fintype.card (QueryWorkspace n m))≃QueryWorkspace n m:=
    (Fintype.equivFin (QueryWorkspace n m)).symm
  apply (fourier_complexSOS_iff n q _).mp
  refine ⟨Fintype.card (QueryWorkspace n m),fun j=>a (e j),
    fun j=>fourierSpace_mono hr (ha (e j)),fun x=>?_⟩
  exact (he x).trans (e.sum_comp (fun j=>Complex.normSq (a j x))).symm

/-- Every actual physical algorithm supplies both valid low-degree SOS
outcome probabilities, so its error is feasible in the literal relaxation. -/
theorem quantumFeasibleErrors_subset_sos (n q : ℕ) (f : Cube n→Bool) :
    quantumFeasibleErrors n q f⊆sosFeasibleErrors
      (LinearMap.range (cutoffMatrix n q).mulVecLin) f := by
  rintro ε ⟨he,m,r,hm,hr,ψ,hψ,G,herr⟩
  let p:=acceptance G.one ψ
  have hp:=physical_acceptance_mem_sos hr hψ G.one
  have hc:=physical_acceptance_mem_sos hr hψ G.zero
  have hpc : isSOS (LinearMap.range (cutoffMatrix n q).mulVecLin) (fun x=>1-p x) := by
    convert hc using 1
    funext x
    have hh:=hψ.output_probabilities G x
    dsimp [p]
    linarith
  refine ⟨p,hp,hpc,fun x=>?_⟩
  have hh:=herr x
  have hpos:=hψ.output_probabilities_mem_unitInterval G x
  have hm:=hψ.output_probabilities G x
  dsimp [p]
  cases hx:f x with
  | false=>
    simp only [hx,Bool.false_eq_true,ite_false,sub_zero] at hh ⊢
    rwa [abs_of_nonneg hpos.2.1]
  | true=>
    simp only [hx,ite_true] at hh ⊢
    rw [abs_of_nonpos (by linarith [hpos.2.2])]
    linarith

 theorem sosError_le_quantumError (n q : ℕ) (f : Cube n→Bool) :
    sosError (LinearMap.range (cutoffMatrix n q).mulVecLin) f≤quantumError n q f := by
  apply le_csInf (quantumFeasibleErrors_nonempty n q f)
  intro ε hε
  exact csInf_le (sosFeasibleErrors_bddBelow _ f)
    (quantumFeasibleErrors_subset_sos n q f hε)

 theorem worstSOSError_le_worstQuantumError (n q : ℕ) :
    worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin)≤worstQuantumError n q := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  exact (sosError_le_quantumError n q f).trans
    (le_csSup (worstQuantumError_bddAbove n q) (Set.mem_range_self f))

 theorem worstQuantumError_le_worstParallelError (n q : ℕ) :
    worstQuantumError n q≤worstParallelError n q := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  exact (quantumError_le_parallelError n q f).trans (parallelError_le_worstParallelError n q f)

#print axioms sosError_le_quantumError
#print axioms worstQuantumError_le_worstParallelError
end AiMath.Quantum
