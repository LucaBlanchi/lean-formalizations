module

public import AiMath.LittlewoodSmallLocalTest
public import AiMath.LittlewoodExposure
public import AiMath.LittlewoodPrescriptions

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

noncomputable def pairBitsEquiv : Fin 4 ≃ Bool × Bool :=
  (finCongr (show 4=Fintype.card (Bool × Bool) by decide)).trans
    (Fintype.equivFin (Bool × Bool)).symm

lemma pairSamples_nodup : pairSamples.Nodup := by decide
lemma pairSamples_finset : pairSamples.toFinset=Finset.univ := by
  ext ⟨x,y⟩
  cases x <;> cases y <;> decide

lemma pairBits_filter_card (p : Bool × Bool → Bool) :
    (Finset.univ.filter (fun k : Fin 4 => p (pairBitsEquiv k))).card =
      (pairSamples.filter p).length := by
  have he : (Finset.univ.filter (fun k : Fin 4 => p (pairBitsEquiv k))).card =
      (Finset.univ.filter (fun x : Bool × Bool => p x)).card :=
    Finset.card_equiv pairBitsEquiv (by intro i; simp)
  rw [he, ← pairSamples_finset, ← List.toFinset_filter]
  exact List.toFinset_card_of_nodup (pairSamples_nodup.filter _)

abbrev SmallRevealIndex (e : ℕ) := { j : ℕ // 0<j ∧ 2*j<e }

/-- The factor on the left has been fixed completely; both of its ends
remain available even when the reveal index exceeds its degree. -/
noncomputable def smallPrescriptionRhs {e : ℕ} (f g : (ZMod 4)[X])
    (b v : Fin e → Bool) (j : ℕ) (T : Finset ℕ)
    (rpl rph rql rqh : ℕ → ZMod 8) : ZMod 8 :=
  prescriptionRhs j
    (prescribedCoeff T rpl (f * endLift b v false))
    (prescribedCoeff T rph (g * endLift b v true))
    (prescribedCoeff T rql (f * endLift b v true))
    (prescribedCoeff T rqh (g * endLift b v false))

/-- The actual two-bit reveal tree in the small-factor case. Activity is
computed using the all-false fresh pair, before either bit is revealed. -/
noncomputable def smallPolynomialTree {e : ℕ} (f g : (ZMod 4)[X])
    (b : Fin e → Bool) (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) :
    (js : List (SmallRevealIndex e)) → (Fin e → Bool) → Exposure js.length
  | [], _ => .leaf true
  | j::js, v => .node
      (decide (j.val ∉ T ∧ ActiveResidues
        (smallRevealedProducts f g b v j.val j.property.1 j.property.2 (false,false))))
      (Finset.univ.filter fun k : Fin 4 => j.val ∈ T ∨
        (signCurrent (smallRevealedProducts f g b v j.val j.property.1 j.property.2
          (pairBitsEquiv k)) : ZMod 8) = smallPrescriptionRhs f g b v j.val T rpl rph rql rqh)
      (fun k => smallPolynomialTree f g b T rpl rph rql rqh js
        (revealWord v j.val j.property.1 j.property.2 (pairBitsEquiv k)))

theorem smallPolynomialTree_valid {e : ℕ} (f g : (ZMod 4)[X])
    (hf : f.coeff 0=1) (hg : g.coeff 0=1) (b : Fin e → Bool)
    (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (SmallRevealIndex e))
    (ho : ∀ j ∈ js, j.val ∉ T → ∀ v,
      OddResidues (smallRevealedProducts f g b v j.val j.property.1 j.property.2 (false,false)))
    (v : Fin e → Bool) : Valid (smallPolynomialTree f g b T rpl rph rql rqh js v) := by
  induction js generalizing v with
  | nil => trivial
  | cons j js ih =>
    constructor
    · intro hactive
      have hp : j.val ∉ T ∧ ActiveResidues
          (smallRevealedProducts f g b v j.val j.property.1 j.property.2 (false,false)) :=
        of_decide_eq_true hactive
      have he0 : 0<e := by have h := j.property.2; omega
      have htest := small_polynomial_local_test_count f g hf hg b v j.val
        j.property.1 j.property.2 (hb he0) (ho j (by simp) hp.1 v) hp.2
        (smallPrescriptionRhs f g b v j.val T rpl rph rql rqh)
      have hc := pairBits_filter_card (fun x =>
        (signCurrent (smallRevealedProducts f g b v j.val j.property.1 j.property.2 x) : ZMod 8) ==
          smallPrescriptionRhs f g b v j.val T rpl rph rql rqh)
      simpa [hp.1] using hc.trans_le htest
    · intro k
      exact ih (fun j hj => ho j (by simp [hj])) _

/-- Adaptive 2^(-r) estimate for paths with at least r active tests. -/
theorem smallPolynomialTree_tail {e : ℕ} (f g : (ZMod 4)[X])
    (hf : f.coeff 0=1) (hg : g.coeff 0=1) (b : Fin e → Bool)
    (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (SmallRevealIndex e))
    (ho : ∀ j ∈ js, j.val ∉ T → ∀ v,
      OddResidues (smallRevealedProducts f g b v j.val j.property.1 j.property.2 (false,false)))
    (v : Fin e → Bool) (r : ℕ) :
    2^r * ((paths (smallPolynomialTree f g b T rpl rph rql rqh js v)).filter
      (fun k => r≤k)).length ≤ 4^js.length :=
  adaptive_tail _ (smallPolynomialTree_valid f g hf hg b hb T rpl rph rql rqh js ho v) r

#print axioms smallPolynomialTree_valid
#print axioms smallPolynomialTree_tail
end AiMath.Littlewood
