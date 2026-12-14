module

public import AiMath.QuantumHammingPredecessorFibers
public import AiMath.QuantumHammingSignedFiber

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

 theorem mergeLabel_up_iff {n : ℕ} (N : Matching n) (p : MatchingWalkPort n) :
    mergeLabel n p=some (true,N)↔p=some ⟨N,none⟩ := by
  cases p with
  | none=>simp [mergeLabel]
  | some p=>
    rcases p with ⟨M,p⟩
    cases p with
    | none=>
      constructor
      · intro h
        have he : M=N :=(Prod.mk.inj (Option.some.inj h)).2
        subst N
        rfl
      · intro h
        cases h
        rfl
    | some ij=>
      rcases ij with ⟨i,j⟩
      by_cases h : i=j <;> simp [mergeLabel,h]
      all_goals
        intro he
        subst N
        simp only [heq_eq_eq,Option.some_ne_none,not_false_eq_true]

 theorem mergeLabel_empty_down_iff (n : ℕ) (p : MatchingWalkPort n) :
    mergeLabel n p=some (false,emptyMatching n)↔p=none := by
  cases p with
  | none=>simp [mergeLabel]
  | some p=>
    rcases p with ⟨M,p⟩
    cases p with
    | none=>simp [mergeLabel]
    | some ij=>
      rcases ij with ⟨i,j⟩
      by_cases hij : i=j
      · simp [mergeLabel,hij]
      · simp only [Option.some_ne_none,iff_false]
        intro h
        have he : residualPairSuccessor M i j hij=emptyMatching n := by
          simpa only [mergeLabel,dif_neg hij,Option.some.injEq,Prod.mk.injEq,true_and] using h
        have hc:=congrArg (fun N : Matching n=>N.val.card) he
        rw [residualPairSuccessor_card] at hc
        simpa [emptyMatching] using hc

 theorem mergeCoefficient_predecessorPort {n : ℕ} (N : Matching n)
    (e : Edge n) (he : e∈N.val) (forward : Bool) :
    mergeCoefficient n (predecessorPort N e he forward)=
      if forward then (((Real.sqrt (2*(N.val.card:ℝ)))⁻¹:ℝ):ℂ) else
        -(((Real.sqrt (2*(N.val.card:ℝ)))⁻¹:ℝ):ℂ) := by
  cases forward
  · have hs : residualPairSuccessor (eraseEdge N e) (predecessorIndexRight N e he)
        (predecessorIndexLeft N e he) (predecessor_indices_ne N e he).symm=N := by
      apply Subtype.ext
      simp only [residualPairSuccessor,insertEdge_val,eraseEdge_val,predecessor_edge_reverse]
      exact Finset.insert_erase he
    simp only [predecessorPort,Bool.false_eq_true,ite_false,mergeCoefficient,
      dif_neg (predecessor_indices_ne N e he).symm,hs]
    simp only [predecessorIndexLeft,predecessorIndexRight,residualRoute_encode]
    simp [not_lt_of_ge e.property.le]
  · have hs : residualPairSuccessor (eraseEdge N e) (predecessorIndexLeft N e he)
        (predecessorIndexRight N e he) (predecessor_indices_ne N e he)=N := by
      apply Subtype.ext
      simp only [residualPairSuccessor,insertEdge_val,eraseEdge_val,predecessor_edge]
      exact Finset.insert_erase he
    simp only [predecessorPort,ite_true,mergeCoefficient,
      dif_neg (predecessor_indices_ne N e he),hs]
    simp only [predecessorIndexLeft,predecessorIndexRight,residualRoute_encode]
    simp [e.property]

#print axioms mergeCoefficient_predecessorPort
end AiMath.Quantum.Hamming
