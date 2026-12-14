module

public import AiMath.QuantumQueryBatchCharacters
public import AiMath.QuantumCubeProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators

abbrev BatchFrequencyIndex (n q : ℕ) := {S : Finset (Fin n) // S ∈ cutoff n q}

def frequencyIndex {Ω : Type*} {n q : ℕ}
    (index : Ω → Fin q → Option (Fin n)) (answer : Ω → Cube q) (j : Ω) : BatchFrequencyIndex n q :=
  ⟨batchFrequency (index j) (answer j),by simpa [cutoff] using batchFrequency_card_le (index j) (answer j)⟩

/-- Grouping an arbitrary initial state by actual odd-query frequencies gives
its exact character expansion, coordinate by coordinate. -/
theorem batchCoefficient_sum {Ω : Type*} {n q : ℕ}
    (index : Ω → Fin q → Option (Fin n)) (answer : Ω → Cube q) (v : Ω → ℂ)
    (c : BatchFrequencyIndex n q → ℂ) (j : Ω) :
    (∑ S : BatchFrequencyIndex n q,c S*batchCoefficient index answer v S.1 j) =
      c (frequencyIndex index answer j)*v j := by
  let S0 := frequencyIndex index answer j
  rw [Finset.sum_eq_single S0]
  · simp [S0,frequencyIndex,batchCoefficient]
  · intro S hS hne
    have hh : batchFrequency (index j) (answer j)≠S.1 := by
      intro h
      apply hne
      exact Subtype.ext h.symm
    simp [batchCoefficient,hh]
  · simp

 theorem batch_state_character_expansion {Ω : Type*} {n q : ℕ}
    (index : Ω → Fin q → Option (Fin n)) (answer : Ω → Cube q) (v : Ω → ℂ)
    (x : Cube n) (j : Ω) :
    (∑ S : BatchFrequencyIndex n q,(walsh S.1 x : ℂ)*batchCoefficient index answer v S.1 j) =
      (walsh (batchFrequency (index j) (answer j)) x : ℂ)*v j :=
  batchCoefficient_sum index answer v _ j

 theorem batchCoefficient_normSq_sum {Ω : Type*} {n q : ℕ}
    (index : Ω → Fin q → Option (Fin n)) (answer : Ω → Cube q) (v : Ω → ℂ) (j : Ω) :
    (∑ S : BatchFrequencyIndex n q,Complex.normSq (batchCoefficient index answer v S.1 j)) =
      Complex.normSq (v j) := by
  let S0 := frequencyIndex index answer j
  rw [Finset.sum_eq_single S0]
  · simp [S0,frequencyIndex,batchCoefficient]
  · intro S hS hne
    have hh : batchFrequency (index j) (answer j)≠S.1 := by
      intro h
      apply hne
      exact Subtype.ext h.symm
    simp [batchCoefficient,hh]
  · simp

/-- The orthogonal frequency components partition the actual initial state's
squared norm, including zero components without introducing filler vectors. -/
theorem batchCoefficient_total_mass {Ω : Type*} [Fintype Ω] {n q : ℕ}
    (index : Ω → Fin q → Option (Fin n)) (answer : Ω → Cube q) (v : Ω → ℂ) :
    (∑ S : BatchFrequencyIndex n q,∑ j,Complex.normSq (batchCoefficient index answer v S.1 j)) =
      ∑ j,Complex.normSq (v j) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => batchCoefficient_normSq_sum index answer v j)

#print axioms batch_state_character_expansion
#print axioms batchCoefficient_total_mass
end AiMath.Quantum
