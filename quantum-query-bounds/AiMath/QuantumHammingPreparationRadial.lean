module

public import AiMath.QuantumHammingPreparationGates

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

noncomputable def preparationRadialState (n j : ℕ) (x : Cube n) (anc coin : Bool) :
    EuclideanSpace ℂ (PreparationPort n) :=
  prodState (ket anc) (matchingRadialPhysicalState n j x coin)

/-- The up/down coin is identifiable from known port labels on the entire
radial support. This statement remains true at the empty-down dummy. -/
theorem radial_failure_support (n j : ℕ) (x : Cube n) (coin : Bool)
    (p : MatchingWalkPort n) (h : isFailurePort p≠coin) :
    (matchingRadialPhysicalState n j x coin).ofLp p=0 := by
  cases coin with
  | false=>
    cases p with
    | none=>exact False.elim (h rfl)
    | some p=>
      obtain ⟨M,p⟩:=p
      cases p with
      | none=>exact radial_down_failure_value n j x M
      | some ik=>exact False.elim (h rfl)
  | true=>
    cases p with
    | none=>exact radial_up_dummy_value n j x
    | some p=>
      obtain ⟨M,p⟩:=p
      cases p with
      | none=>exact False.elim (h rfl)
      | some ik=>exact radial_up_pair_value n j x M ik.1 ik.2

 theorem preparationRadial_reflection (n j : ℕ) (x : Cube n) (anc coin : Bool)
    (p : PreparationPort n→Bool) (b : Bool)
    (hp : ∀q:PreparationPort n,q.1=anc→isFailurePort q.2=coin→p q=b) :
    knownPredicatePhase p (preparationRadialState n j x anc coin)=
      (if b then (-1:ℂ) else 1) •preparationRadialState n j x anc coin := by
  ext q
  rw [knownPredicatePhase_apply]
  conv_lhs => simp only [preparationRadialState, prodState_apply]
  by_cases ha:q.1=anc
  · by_cases hc:isFailurePort q.2=coin
    · rw [hp q ha hc]
      cases b <;>simp [preparationRadialState,prodState_apply]
    · rw [radial_failure_support n j x coin q.2 hc]
      cases b <;>simp [preparationRadialState,prodState_apply,radial_failure_support n j x coin q.2 hc]
  · cases b <;>simp [ket_apply,ha,preparationRadialState,prodState_apply]

 theorem preparationInputReflection_radial (n j : ℕ) (x : Cube n) (anc coin : Bool) :
    preparationInputReflection n (preparationRadialState n j x anc coin)=
      (if (!anc)&&coin then (-1:ℂ) else 1) •preparationRadialState n j x anc coin := by
  apply preparationRadial_reflection
  intro q ha hc
  simp [preparationInputPredicate,ha,hc]

 theorem preparationSuccessReflection_radial (n j : ℕ) (x : Cube n) (anc coin : Bool) :
    preparationSuccessReflection n (preparationRadialState n j x anc coin)=
      (if anc&&(!coin) then (-1:ℂ) else 1) •preparationRadialState n j x anc coin := by
  apply preparationRadial_reflection
  intro q ha hc
  simp [preparationSuccessPredicate,ha,hc]

#print axioms preparationInputReflection_radial
#print axioms preparationSuccessReflection_radial
end AiMath.Quantum.Hamming
