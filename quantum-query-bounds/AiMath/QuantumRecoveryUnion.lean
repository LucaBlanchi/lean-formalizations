module

public import AiMath.QuantumRecoveryProbability

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open _root_.QuantumQuery
attribute [local instance] Classical.propDecidable

 theorem recovery_union_transition_subset {D R ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : QuantumAlgorithm D R (Finset ι)) (f : D→R) (S : Finset ι)
    (hA : A.prob f {F|F⊆S}=1) (hB : B.prob f {F|F⊆S}=1) :
    (∑E:Finset ι,B.prob f {E}*(A.mapOutput (fun F=>E∪F)).prob f {F|F⊆S})=1 := by
  calc
    _ = ∑E:Finset ι,B.prob f {E} := by
      apply Finset.sum_congr rfl
      intro E hE
      by_cases hES : E⊆S
      · rw [recovery_union_subset_one A f S E hA hES,mul_one]
      · rw [recovery_prob_zero_of_outside B f {F|F⊆S} hB E hES,zero_mul]
    _ = 1 := recovery_prob_sum B f

 theorem recovery_union_transition_fail {D R ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : QuantumAlgorithm D R (Finset ι)) (f : D→R) (S : Finset ι)
    (hA : A.prob f {F|F⊆S}=1) (hB : B.prob f {F|F⊆S}=1) :
    (∑E:Finset ι,B.prob f {E}*(A.mapOutput (fun F=>E∪F)).prob f ({S}ᶜ))≤
      B.prob f ({S}ᶜ)*A.prob f ({S}ᶜ) := by
  calc
    _ ≤ ∑E:Finset ι,if E=S then 0 else B.prob f {E}*A.prob f ({S}ᶜ) := by
      apply Finset.sum_le_sum
      intro E hE
      by_cases heq : E=S
      · subst E
        rw [recovery_union_complete_fail_zero A f S hA]
        simp
      · simp only [heq,ite_false]
        by_cases hES : E⊆S
        · exact mul_le_mul_of_nonneg_left (recovery_union_fail_le A f S E hES)
            (B.prob_nonneg f _)
        · rw [recovery_prob_zero_of_outside B f {F|F⊆S} hB E hES,zero_mul,zero_mul]
    _ = B.prob f ({S}ᶜ)*A.prob f ({S}ᶜ) := by
      rw [recovery_prob_eq_sum_singleton B f ({S}ᶜ),Finset.sum_filter,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro E hE
      by_cases heq : E=S <;> simp [heq]

#print axioms recovery_union_transition_subset
#print axioms recovery_union_transition_fail
end AiMath.Quantum
