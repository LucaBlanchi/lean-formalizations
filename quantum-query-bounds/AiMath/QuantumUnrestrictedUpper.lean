module

public import AiMath.QuantumQueryFairCoin
public import AiMath.QuantumProbabilityDimensions

@[expose] public section

namespace AiMath.Quantum

 theorem retainedFraction_complement (n q : ℕ) :
    1-retainedFraction n q=missingFraction n q := by
  have h := fourier_partition_real_card n q
  have hr : (Fintype.card (RetainedFourier n q) : ℝ)=(cutoff n q).card := by
    simp [RetainedFourier]
  rw [hr] at h
  unfold retainedFraction missingFraction
  have hN : (2:ℝ)^n ≠ 0 := by positivity
  field_simp [hN]
  linarith

/-- Literal unrestricted upper bound for the actual binomial tail. -/
theorem quantumError_le_binomialTail (n q : ℕ) (f : Cube n → Bool) :
    quantumError n q f ≤ binomialTail n q := by
  have h := quantumError_le_missingFraction n q f
  rwa [retainedFraction_complement,missingFraction_eq_binomialTail] at h

 theorem worstQuantumError_bddAbove (n q : ℕ) :
    BddAbove (Set.range (quantumError n q)) := by
  refine ⟨1,?_⟩
  rintro e ⟨f,rfl⟩
  exact quantumError_le_one n q f

 theorem worstQuantumError_nonneg (n q : ℕ) : 0 ≤ worstQuantumError n q := by
  have h := le_csSup (worstQuantumError_bddAbove n q)
    (show quantumError n q (fun _ => false) ∈ Set.range (quantumError n q) from ⟨_,rfl⟩)
  exact (quantumError_nonneg n q _).trans h

 theorem worstQuantumError_le_binomialTail (n q : ℕ) :
    worstQuantumError n q ≤ binomialTail n q := by
  apply csSup_le (show (Set.range (quantumError n q)).Nonempty from ⟨_,⟨fun _ => false,rfl⟩⟩)
  rintro e ⟨f,rfl⟩
  exact quantumError_le_binomialTail n q f

 theorem worstQuantumError_full (n : ℕ) : worstQuantumError n n=0 := by
  apply le_antisymm
  · apply csSup_le (show (Set.range (quantumError n n)).Nonempty from ⟨_,⟨fun _ => false,rfl⟩⟩)
    rintro e ⟨f,rfl⟩
    exact (quantumError_full n f).le
  · exact worstQuantumError_nonneg n n

 theorem quantumThreshold_le_full (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    quantumThreshold n ε ≤ n := by
  apply Nat.sInf_le
  exact (worstQuantumError_full n).le.trans hε

#print axioms quantumError_le_binomialTail
#print axioms worstQuantumError_le_binomialTail
#print axioms quantumThreshold_le_full
end AiMath.Quantum
