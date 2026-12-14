module

public import AiMath.QuantumQueryInterrogationUpper

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder ComplexOrder
open Matrix

/-- A genuine zero-query fair-coin instrument, for every input dimension. -/
theorem half_mem_quantumFeasibleErrors (n q : ℕ) (f : Cube n → Bool) :
    (1/2:ℝ) ∈ quantumFeasibleErrors n q f := by
  let j0 : QueryWorkspace n 1 := (0,none,false)
  let v : QueryWorkspace n 1 → ℝ := fun j => if j=j0 then 1 else 0
  let ψ : Cube n → QueryWorkspace n 1 → ℂ := fun _ j => (v j : ℂ)
  have hv : (∑ j,Complex.normSq ((v j : ℂ)))=1 := by simp [v]
  have hψ : PhysicalBitCircuit n 1 0 ψ := PhysicalBitCircuit.initial _ hv
  let E : Matrix (QueryWorkspace n 1) (QueryWorkspace n 1) ℝ := (1/2:ℝ) • 1
  have hE : E.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hc : 1-E=E := by
    ext i j
    by_cases h : i=j <;> simp [E,Matrix.one_apply,h] <;> norm_num
  have hEc : (1-E).PosSemidef := by rw [hc]; exact hE
  obtain ⟨G,hG⟩ := binaryInstrument_of_real_povm_probabilities E hE hEc
  have hp : v ⬝ᵥ (E *ᵥ v) = (1/2:ℝ) := by
    simp [E,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,dotProduct,v]
  have h1 (x : Cube n) : acceptance G.one ψ x = (1/2:ℝ) := by
    exact (hG v).1.trans hp
  have hp0 : v ⬝ᵥ ((1-E) *ᵥ v) = (1/2:ℝ) := by rw [hc]; exact hp
  have h0 (x : Cube n) : acceptance G.zero ψ x = (1/2:ℝ) := by
    exact (hG v).2.trans hp0
  refine ⟨by norm_num,1,0,by norm_num,Nat.zero_le q,ψ,hψ,G,?_⟩
  intro x
  cases hf : f x with
  | false => simpa [hf] using (h1 x).le
  | true => simpa [hf] using (h0 x).le

 theorem quantumError_le_half (n q : ℕ) (f : Cube n → Bool) :
    quantumError n q f ≤ (1/2:ℝ) :=
  csInf_le (quantumFeasibleErrors_bddBelow n q f) (half_mem_quantumFeasibleErrors n q f)

/-- The unrestricted interrogation upper bound stated in §1, including all
budgets on either side of n/2. -/
theorem quantumError_le_missingFraction (n q : ℕ) (f : Cube n → Bool) :
    quantumError n q f ≤ 1-retainedFraction n q := by
  have hα := retainedFraction_pos n q
  have hα1 := retainedFraction_le_one n q
  by_cases hh : (1/2:ℝ) ≤ retainedFraction n q
  · apply (quantumError_interrogation_upper n q f).trans
    apply (div_le_iff₀ (by positivity : 0<2*retainedFraction n q)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hα1)
      (show 0≤2*retainedFraction n q-1 by linarith)]
  · exact (quantumError_le_half n q f).trans (by linarith)

/-- At the full-input budget, all inputs can be recovered exactly by the
constructed physical interrogation algorithm. -/
theorem retainedFraction_full (n : ℕ) : retainedFraction n n = 1 := by
  have hc : cutoff n n=Finset.univ := by
    ext S
    simp only [cutoff,Finset.mem_filter,Finset.mem_univ,true_and]
    simpa using Finset.card_le_univ S
  simp [retainedFraction,hc]

 theorem quantumError_full (n : ℕ) (f : Cube n → Bool) : quantumError n n f=0 := by
  apply le_antisymm
  · have hh := quantumError_le_missingFraction n n f
    simpa [retainedFraction_full] using hh
  · exact quantumError_nonneg n n f

#print axioms quantumError_le_missingFraction
#print axioms quantumError_full
end AiMath.Quantum
