module

public import AiMath.QuantumRecoveryUnion

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open _root_.QuantumQuery
attribute [local instance] Classical.propDecidable

/-- Fixed fresh repetition and union of a no-false-positive recovery circuit.
The constructed circuit is independent of the unknown marked set. Its query
count is exactly J times the old count on every input; the failure power is
derived from the actual deferred-measurement composition law. -/
theorem recovery_fixed_union {D R ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : QuantumAlgorithm D R (Finset ι)) (J : ℕ) :
    ∃ B : QuantumAlgorithm D R (Finset ι),
      B.query=iterQuery A.query J ∧ B.numQueries=J*A.numQueries ∧
      ∀(f:D→R)(S:Finset ι),A.prob f {F|F⊆S}=1→
        B.prob f {F|F⊆S}=1 ∧
        B.prob f ({S}ᶜ)≤(A.prob f ({S}ᶜ))^J := by
  classical
  induction J with
  | zero =>
    let B : QuantumAlgorithm D R (Finset ι) :=
      {query:=A.query,numQueries:=0,unitaries:=fun _=>LinearIsometryEquiv.refl ℂ _,
       initState:=0,output:=fun _=>∅}
    refine ⟨B,rfl,(by simp [B]),?_⟩
    intro f S hA
    constructor
    · rw [B.prob_def]
      have hf : Finset.univ.filter (fun p=>B.output p∈{F:Finset ι|F⊆S})=Finset.univ := by
        ext p
        simp [B]
      rw [hf]
      exact B.sum_norm_sq_finalState f
    · simpa only [pow_zero] using B.prob_le_one f ({S}ᶜ)
  | succ J ih =>
    obtain ⟨B,hBQ,hBn,hB⟩ := ih
    let child : Finset ι→QuantumAlgorithm D R (Finset ι) :=
      fun E=>liftIterQuery J (A.mapOutput (fun F=>E∪F))
    have hCQ : ∀E,(child E).query=iterQuery A.query J := by
      intro E
      exact liftIterQuery_query J (A.mapOutput (fun F=>E∪F))
    have hCn : ∀E,(child E).numQueries=A.numQueries := by
      intro E
      simp [child]
    let B' := composeAdaptive (iterQuery A.query J) B hBQ hBn child hCQ hCn
    refine ⟨B',rfl,?_,?_⟩
    · change J*A.numQueries+A.numQueries=(J+1)*A.numQueries
      rw [Nat.add_mul,one_mul]
    · intro f S hA
      obtain ⟨hsub,hfail⟩ := hB f S hA
      have hp (C:Set (Finset ι)) : B'.prob f C=
          ∑E:Finset ι,B.prob f {E}*(A.mapOutput (fun F=>E∪F)).prob f C := by
        rw [composeAdaptive_prob_fintype]
        apply Finset.sum_congr rfl
        intro E hE
        rw [show (child E).prob f C=(A.mapOutput (fun F=>E∪F)).prob f C from
          liftIterQuery_prob J _ f C]
      constructor
      · rw [hp]
        exact recovery_union_transition_subset A B f S hA hsub
      · rw [hp]
        calc
          _ ≤ B.prob f ({S}ᶜ)*A.prob f ({S}ᶜ) :=
            recovery_union_transition_fail A B f S hA hsub
          _ ≤ (A.prob f ({S}ᶜ))^J*A.prob f ({S}ᶜ) :=
            mul_le_mul_of_nonneg_right hfail (A.prob_nonneg f _)
          _ = (A.prob f ({S}ᶜ))^(J+1) := (pow_succ _ _).symm

#print axioms recovery_fixed_union
end AiMath.Quantum
