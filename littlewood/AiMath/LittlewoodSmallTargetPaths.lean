module

public import AiMath.LittlewoodSmallHistory
public import AiMath.LittlewoodAdaptivePaths

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

def smallTargetBits {e : ℕ} (V : Fin e → Bool) (j : SmallRevealIndex e) : Bool × Bool :=
  (V ⟨j.val,by have := j.property; omega⟩,
   V ⟨e-j.val,by have := j.property; omega⟩)

noncomputable def smallTargetTrace {e : ℕ} (V : Fin e → Bool) :
    (js : List (SmallRevealIndex e)) → Fin js.length → Fin 4
  | [], i => Fin.elim0 i
  | j::js, i => (Fin.cons (α:=fun _ => Fin 4)
      (pairBitsEquiv.symm (smallTargetBits V j)) (smallTargetTrace V js)) i

def SmallConsecutiveFrom {e : ℕ} : ℕ → List (SmallRevealIndex e) → Prop
  | _, [] => True
  | k, j::js => j.val=k ∧ SmallConsecutiveFrom (k+1) js

noncomputable def smallTargetPasses {e : ℕ} (f g : (ZMod 4)[X])
    (b V : Fin e → Bool) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) (j : ℕ) : Prop :=
  (signCurrent (smallTargetResidues f g b V j) : ZMod 8)=
    smallPrescriptionRhs f g b V j T rpl rph rql rqh

noncomputable def smallTargetActive {e : ℕ} (f g : (ZMod 4)[X])
    (b V : Fin e → Bool) (T : Finset ℕ) (j : ℕ) : Bool :=
  decide (j∉T ∧ ActiveResidues (smallTargetResidues f g b V j))

noncomputable def smallTargetActiveCount {e : ℕ} (f g : (ZMod 4)[X])
    (b V : Fin e → Bool) (T : Finset ℕ) (js : List (SmallRevealIndex e)) : ℕ :=
  (js.filter (fun j => smallTargetActive f g b V T j.val)).length

theorem smallTargetTrace_follows {e : ℕ} (f g : (ZMod 4)[X])
    (b V : Fin e → Bool) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (SmallRevealIndex e)) (k : ℕ) (hc : SmallConsecutiveFrom k js)
    (hp : ∀ j ∈ js, j.val ∉ T → smallTargetPasses f g b V T rpl rph rql rqh j.val)
    (v : Fin e → Bool) (hv : SamePast v V k) :
    followsExposure (smallPolynomialTree f g b T rpl rph rql rqh js v) (smallTargetTrace V js) := by
  induction js generalizing k v with
  | nil => trivial
  | cons j js ih =>
    obtain ⟨hjk,hseq⟩ := hc
    have hvj : SamePast v V j.val := by simpa [hjk] using hv
    have hseq' : SmallConsecutiveFrom (j.val+1) js := by simpa [hjk] using hseq
    simp only [smallPolynomialTree, smallTargetTrace, followsExposure, Fin.cons_zero,
      Fin.cons_succ, Equiv.apply_symm_apply]
    constructor
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjT : j.val ∈ T
      · exact Or.inl hjT
      · apply Or.inr
        rw [pairBitsEquiv.apply_symm_apply]
        dsimp only [smallTargetBits]
        rw [smallRevealedProducts_match_target f g b v V j.val j.property.1 j.property.2 hvj]
        rw [smallPrescriptionRhs_same_past f g b v V j.val j.property.1
          (by have := j.property; omega) hvj]
        exact hp j (by simp) hjT
    · apply ih (k:=j.val+1) hseq'
      · intro l hl
        exact hp l (by simp [hl])
      · exact advance_same_past v V j.val j.property.1 j.property.2 hvj

/-- The activity count seen along a target's trace agrees exactly with the
static count computed from its actual product coefficients. -/
theorem smallTargetTrace_activity {e : ℕ} (f g : (ZMod 4)[X])
    (hf : f.coeff 0=1) (hg : g.coeff 0=1) (b V : Fin e → Bool)
    (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (SmallRevealIndex e)) (k : ℕ) (hc : SmallConsecutiveFrom k js)
    (ho : ∀ j ∈ js, j.val ∉ T → ∀ v,
      OddResidues (smallRevealedProducts f g b v j.val j.property.1 j.property.2 (false,false)))
    (v : Fin e → Bool) (hv : SamePast v V k) :
    activeCountExposure (smallPolynomialTree f g b T rpl rph rql rqh js v) (smallTargetTrace V js) =
      smallTargetActiveCount f g b V T js := by
  induction js generalizing k v with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨hjk,hseq⟩ := hc
    have hvj : SamePast v V j.val := by simpa [hjk] using hv
    have hseq' : SmallConsecutiveFrom (j.val+1) js := by simpa [hjk] using hseq
    have he0 : 0<e := by have := j.property.2; omega
    have hact : decide (j.val ∉ T ∧ ActiveResidues
        (smallRevealedProducts f g b v j.val j.property.1 j.property.2 (false,false))) =
          smallTargetActive f g b V T j.val := by
      by_cases hjT : j.val ∈ T
      · simp [smallTargetActive, hjT]
      · have heq := small_polynomial_activity_predictable f g hf hg b v j.val
          j.property.1 j.property.2 (hb he0) (ho j (by simp) hjT v)
          (V ⟨j.val,by have := j.property; omega⟩,
           V ⟨e-j.val,by have := j.property; omega⟩)
        rw [smallRevealedProducts_match_target f g b v V j.val j.property.1 j.property.2 hvj] at heq
        simp [smallTargetActive, hjT, heq]
    simp only [smallPolynomialTree, smallTargetTrace, activeCountExposure, Fin.cons_zero,
      Fin.cons_succ, Equiv.apply_symm_apply]
    have htail : activeCountExposure (smallPolynomialTree f g b T rpl rph rql rqh js
        (revealWord v j.val j.property.1 j.property.2 (smallTargetBits V j)))
        (smallTargetTrace V js) = smallTargetActiveCount f g b V T js := by
      apply ih (k:=j.val+1) hseq'
      · intro l hl
        exact ho l (by simp [hl])
      · exact advance_same_past v V j.val j.property.1 j.property.2 hvj
    rw [htail, hact]
    cases ha : smallTargetActive f g b V T j.val <;> simp [smallTargetActiveCount, ha]

#print axioms smallTargetTrace_follows
#print axioms smallTargetTrace_activity
end AiMath.Littlewood
