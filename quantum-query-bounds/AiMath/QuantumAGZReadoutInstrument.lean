module

public import AiMath.QuantumQueryTargets

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def readoutBinaryInstrument {κ : Type*} [Fintype κ] [DecidableEq κ]
    (out : κ→Bool) : BinaryInstrument κ where
  zero := Matrix.diagonal (fun j=>if out j then 0 else 1)
  one := Matrix.diagonal (fun j=>if out j then 1 else 0)
  complete := by
    ext i j
    by_cases hij : i=j
    · subst j
      cases hout : out i <;> simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hout]
    · simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hij]

 theorem readout_wrong_mass_zero {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (out : κ→Bool) (ψ : Cube n→κ→ℂ) (f : Cube n→Bool)
    (hspec : ∀x j,out j≠f x→ψ x j=0) (x : Cube n) :
    (if f x then acceptance (readoutBinaryInstrument out).zero ψ x else
      acceptance (readoutBinaryInstrument out).one ψ x)=0 := by
  cases hf : f x <;>
    simp only [hf,Bool.false_eq_true,ite_false,ite_true,readoutBinaryInstrument,acceptance]
  all_goals
    apply Finset.sum_eq_zero
    intro j hj
    change Complex.normSq ((Matrix.diagonal _ *ᵥψ x) j)=0
    rw [Matrix.mulVec_diagonal]
    cases ho : out j <;> (try simp only [ho,Bool.false_eq_true,ite_false,ite_true,zero_mul,one_mul,Complex.normSq_zero])
    all_goals
      rw [hspec x j (by simp [ho,hf]),Complex.normSq_zero]

 theorem quantum_exact_feasible_of_readout {n m q : ℕ} (hm : 0<m)
    (ψ : Cube n→QueryWorkspace n m→ℂ) (hψ : PhysicalBitCircuit n m q ψ)
    (out : QueryWorkspace n m→Bool) (f : Cube n→Bool)
    (hspec : ∀x j,out j≠f x→ψ x j=0) :
    (0:ℝ)∈quantumFeasibleErrors n q f := by
  refine ⟨le_rfl,m,q,hm,le_rfl,ψ,hψ,readoutBinaryInstrument out,fun x=>?_⟩
  exact (readout_wrong_mass_zero out ψ f hspec x).le

 theorem quantumError_eq_zero_of_readout {n m q : ℕ} (hm : 0<m)
    (ψ : Cube n→QueryWorkspace n m→ℂ) (hψ : PhysicalBitCircuit n m q ψ)
    (out : QueryWorkspace n m→Bool) (f : Cube n→Bool)
    (hspec : ∀x j,out j≠f x→ψ x j=0) :
    quantumError n q f=0 := by
  apply le_antisymm
  · exact csInf_le (quantumFeasibleErrors_bddBelow n q f)
      (quantum_exact_feasible_of_readout hm ψ hψ out f hspec)
  · exact quantumError_nonneg n q f

#print axioms quantumError_eq_zero_of_readout
end AiMath.Quantum
