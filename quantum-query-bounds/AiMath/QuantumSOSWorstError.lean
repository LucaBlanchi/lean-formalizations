module

public import AiMath.QuantumSOSMinimax

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sosFeasibleErrors (V : Submodule ℝ (ι → ℝ)) (f : ι → Bool) : Set ℝ :=
  {e | ∃ p,isSOS V p ∧ isSOS V (fun i => 1-p i) ∧
    ∀ i,|p i-(if f i then 1 else 0)|≤e}

noncomputable def sosError (V : Submodule ℝ (ι → ℝ)) (f : ι → Bool) : ℝ :=
  sInf (sosFeasibleErrors V f)

noncomputable def worstSOSError (V : Submodule ℝ (ι → ℝ)) : ℝ :=
  sSup (Set.range (sosError V))

 theorem sosFeasibleErrors_bddBelow [Nonempty ι]
    (V : Submodule ℝ (ι → ℝ)) (f : ι → Bool) : BddBelow (sosFeasibleErrors V f) := by
  refine ⟨0,?_⟩
  rintro e ⟨p,_,_,hp⟩
  exact (abs_nonneg _).trans (hp (Classical.arbitrary ι))

/-- The order of maximum over Boolean functions and least feasible error is
proved explicitly, rather than replaced by a common-error convention. -/
theorem worstSOSError_dual_formula [Nonempty ι] (P : Matrix ι ι ℝ)
    (hPt : P.transpose=P) (hP : P*P=P)
    (hone : (fun _ => (1:ℝ)) ∈ LinearMap.range P.mulVecLin) :
    ∃ l ∈ normalizedSOSDual (LinearMap.range P.mulVecLin),
      worstSOSError (LinearMap.range P.mulVecLin)=negativeMass l ∧
      ∀ a ∈ normalizedSOSDual (LinearMap.range P.mulVecLin),
        negativeMass a≤negativeMass l := by
  classical
  let V := LinearMap.range P.mulVecLin
  obtain ⟨l,hl,hfeas,hmin⟩ := sos_minimax_witness P hPt hP hone
  have hnonempty (f : ι → Bool) : (sosFeasibleErrors V f).Nonempty :=
    ⟨negativeMass l,hfeas f⟩
  have hupper (f : ι → Bool) : sosError V f≤negativeMass l :=
    csInf_le (sosFeasibleErrors_bddBelow V f) (hfeas f)
  have hbounded : BddAbove (Set.range (sosError V)) :=
    ⟨negativeMass l,by rintro e ⟨f,rfl⟩; exact hupper f⟩
  let f : ι → Bool := fun i => decide (l i<0)
  have hlower : negativeMass l≤sosError V f := by
    apply le_csInf (hnonempty f)
    rintro e ⟨p,hp,_,he⟩
    apply negativeMass_le_error l p e hl.2 (hl.1 p hp)
    intro i
    simpa only [f,negativeIndicator,decide_eq_true_eq] using he i
  refine ⟨l,hl,le_antisymm ?_ ?_,?_⟩
  · exact csSup_le (Set.range_nonempty _) (by rintro e ⟨f',rfl⟩; exact hupper f')
  · exact hlower.trans (le_csSup hbounded (Set.mem_range_self f))
  · intro a ha
    exact negativeMass_le_common_error V a ha _ hfeas

#print axioms worstSOSError_dual_formula
end AiMath.Quantum
