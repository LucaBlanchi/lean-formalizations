module

public import AiMath.QuantumQueryPOVM

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

/-- Feasible worst-input errors for actual unitary bit-oracle circuits with
an arbitrary finite ancillary register and a complete two-output instrument.
The query budget is at most q; no Fourier or SOS conclusion is assumed. -/
def quantumFeasibleErrors (n q : ℕ) (f : Cube n → Bool) : Set ℝ :=
  {e | 0 ≤ e ∧ ∃ (m r : ℕ) (_hm : 0 < m) (_hr : r ≤ q)
      (ψ : Cube n → QueryWorkspace n m → ℂ)
      (_hψ : PhysicalBitCircuit n m r ψ)
      (G : BinaryInstrument (QueryWorkspace n m)),
        ∀ x, (if f x then acceptance G.zero ψ x else acceptance G.one ψ x) ≤ e}

/-- Least physical worst-input error, as in §1 of the manuscript. -/
noncomputable def quantumError (n q : ℕ) (f : Cube n → Bool) : ℝ :=
  sInf (quantumFeasibleErrors n q f)

/-- Worst total Boolean function at a fixed query budget. -/
noncomputable def worstQuantumError (n q : ℕ) : ℝ :=
  sSup (Set.range (quantumError n q))

/-- The uniform query threshold; proving the feasible budget set nonempty is
part of the eventual full interrogation upper bound, not assumed here. -/
noncomputable def quantumThreshold (n : ℕ) (ε : ℝ) : ℕ :=
  sInf {q : ℕ | worstQuantumError n q ≤ ε}

 theorem quantumFeasibleErrors_bddBelow (n q : ℕ) (f : Cube n → Bool) :
    BddBelow (quantumFeasibleErrors n q f) := ⟨0,fun _ h => h.1⟩

/-- A zero-query constant-output algorithm makes the feasible-error set
nonempty, including at the boundary cases n=0 and q=0. -/
theorem one_mem_quantumFeasibleErrors (n q : ℕ) (f : Cube n → Bool) :
    (1:ℝ) ∈ quantumFeasibleErrors n q f := by
  let j0 : QueryWorkspace n 1 := (0,none,false)
  let v : QueryWorkspace n 1 → ℂ := fun j => if j=j0 then 1 else 0
  have hv : (∑ j,Complex.normSq (v j))=1 := by simp [v]
  let ψ : Cube n → QueryWorkspace n 1 → ℂ := fun _ => v
  have hψ : PhysicalBitCircuit n 1 0 ψ := PhysicalBitCircuit.initial v hv
  let G : BinaryInstrument (QueryWorkspace n 1) := ⟨1,0,by simp⟩
  refine ⟨by norm_num,1,0,by norm_num,Nat.zero_le q,ψ,hψ,G,?_⟩
  intro x
  have hh := hψ.output_probabilities_mem_unitInterval G x
  cases hx : f x with
  | false => simpa [hx] using hh.2.2
  | true => simpa [hx] using hh.1.2

 theorem quantumFeasibleErrors_nonempty (n q : ℕ) (f : Cube n → Bool) :
    (quantumFeasibleErrors n q f).Nonempty := ⟨1,one_mem_quantumFeasibleErrors n q f⟩

 theorem quantumError_nonneg (n q : ℕ) (f : Cube n → Bool) :
    0 ≤ quantumError n q f :=
  le_csInf (quantumFeasibleErrors_nonempty n q f) (fun _ h => h.1)

 theorem quantumError_le_one (n q : ℕ) (f : Cube n → Bool) :
    quantumError n q f ≤ 1 :=
  csInf_le (quantumFeasibleErrors_bddBelow n q f) (one_mem_quantumFeasibleErrors n q f)

#print axioms quantumError_nonneg
#print axioms quantumError_le_one
end AiMath.Quantum
