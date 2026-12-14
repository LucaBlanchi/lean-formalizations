module

public import AiMath.QuantumAGZPhysicalRun
public import AiMath.QuantumAGZReadoutInstrument
public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.ExactQuantumComposition

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix Cslib Cslib.Quantum PaperLib.QueryComplexity

/-- A proved modulus-two exact-readout algorithm yields error zero in the
paper's physical standard bit-query model, with the same query count. The
answer modulus is explicitly fixed to two. -/
theorem readoutComputableInMod2_quantumError_eq_zero {n T : ℕ} (f : Cube n→Bool)
    (h : ReadoutComputableInMod 2 f T) : quantumError n T f=0 := by
  classical
  obtain ⟨W,hW,A,hA⟩ := h
  let j := agzWorkspaceEmbedding n W
  let ψ : Cube n→QueryWorkspace n (Fintype.card W+1)→ℂ :=
    fun x=>(AiMath.QuantumAGZCompat.extendByZero j (A.finalState x)).ofLp
  have hψ : PhysicalBitCircuit n (Fintype.card W+1) T ψ :=
    agz_runValue_physical W A.unitary A.init A.norm_init T
  let out : QueryWorkspace n (Fintype.card W+1)→Bool := Function.extend j A.readout (fun _=>false)
  apply quantumError_eq_zero_of_readout (Nat.succ_pos _) ψ hψ out f
  intro x p hwrong
  by_cases hp : p∈Set.range j
  · obtain ⟨a,rfl⟩ := hp
    change (AiMath.QuantumAGZCompat.extendByZero j (A.finalState x)).ofLp (j a)=0
    rw [agz_extend_apply_emb]
    apply hA x a
    have ho : out (j a)=A.readout a := j.injective.extend_apply A.readout (fun _=>false) a
    rwa [ho] at hwrong
  · exact AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero hp (A.finalState x)

#print axioms readoutComputableInMod2_quantumError_eq_zero
end AiMath.Quantum
