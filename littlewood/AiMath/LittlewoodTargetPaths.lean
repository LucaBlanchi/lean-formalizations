module

public import AiMath.LittlewoodPolynomialTree
public import AiMath.LittlewoodTreePaths
public import AiMath.LittlewoodHistoryAdvance

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- The actual next four raw bits of a target pair of lift words. -/
def targetBits {d e : ℕ} (U : Fin d → Bool) (V : Fin e → Bool)
    (j : RevealIndex d e) : FourBits :=
  (U ⟨j.val,by have := j.property; omega⟩,
   U ⟨d-j.val,by have := j.property; omega⟩,
   V ⟨j.val,by have := j.property; omega⟩,
   V ⟨e-j.val,by have := j.property; omega⟩)

noncomputable def targetTrace {d e : ℕ} (U : Fin d → Bool) (V : Fin e → Bool)
    (T : Finset ℕ) : (js : List (RevealIndex d e)) →
      Fin (js.map (revealCap T)).length → Fin 16
  | [], i => Fin.elim0 i
  | j::js, i => (Fin.cons (α:=fun _ => Fin 16) (fourBitsEquiv.symm (targetBits U V j)) (targetTrace U V T js)) i

def ConsecutiveFrom {d e : ℕ} : ℕ → List (RevealIndex d e) → Prop
  | _, [] => True
  | k, j::js => j.val=k ∧ ConsecutiveFrom (k+1) js

noncomputable def targetPasses {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) (j : ℕ) : Prop :=
  (signCurrent ((endLift a U false * endLift b V false).coeff j,
     (endLift a U true * endLift b V true).coeff j,
     (endLift a U false * endLift b V true).coeff j,
     (endLift a U true * endLift b V false).coeff j) : ZMod 8) =
       polynomialPrescriptionRhs a U b V j T rpl rph rql rqh

/-- Every target satisfying the coefficient identities follows its actual
reveal trace. The proof advances past agreement one pair at a time; it does
not assume that unrevealed target bits were known at a node. -/
theorem targetTrace_follows {d e : ℕ}
    (a U : Fin d → Bool) (b V : Fin e → Bool)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (RevealIndex d e)) (k : ℕ)
    (hc : ConsecutiveFrom k js)
    (hp : ∀ j ∈ js, j.val ∉ T → targetPasses a U b V T rpl rph rql rqh j.val)
    (u : Fin d → Bool) (v : Fin e → Bool)
    (hu : SamePast u U k) (hv : SamePast v V k) :
    follows (polynomialTree a b T rpl rph rql rqh js u v) (targetTrace U V T js) := by
  induction js generalizing k u v with
  | nil => trivial
  | cons j js ih =>
    obtain ⟨hjk,hseq⟩ := hc
    have huj : SamePast u U j.val := by simpa [hjk] using hu
    have hvj : SamePast v V j.val := by simpa [hjk] using hv
    have hseq' : ConsecutiveFrom (j.val+1) js := by simpa [hjk] using hseq
    simp only [polynomialTree, targetTrace, follows, Fin.cons_zero, Fin.cons_succ,
      Equiv.apply_symm_apply]
    constructor
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjT : j.val ∈ T
      · exact Or.inl hjT
      · apply Or.inr
        rw [fourBitsEquiv.apply_symm_apply]
        change (signCurrent (revealedProducts a u b v j.val j.property.1
          j.property.2.1 j.property.2.2 (targetBits U V j)) : ZMod 8) = _
        dsimp only [targetBits]
        rw [revealedProducts_match_target a u U b v V j.val j.property.1
          j.property.2.1 j.property.2.2 huj hvj]
        rw [polynomialPrescriptionRhs_same_past a u U b v V j.val j.property.1
          (by have := j.property; omega) (by have := j.property; omega) huj hvj]
        exact hp j (by simp) hjT
    · apply ih (k:=j.val+1) hseq'
      · intro l hl
        exact hp l (by simp [hl])
      · exact advance_same_past u U j.val j.property.1 j.property.2.1 huj
      · exact advance_same_past v V j.val j.property.1 j.property.2.2 hvj

#print axioms targetTrace_follows
end AiMath.Littlewood
