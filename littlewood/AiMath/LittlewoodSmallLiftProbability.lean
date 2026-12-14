module

public import AiMath.LittlewoodSmallTransport
public import AiMath.LittlewoodAdaptiveProbability
public import AiMath.LittlewoodDenseProbability

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The 2^(-r) estimate on the original factor-lift word. Both acceptance
and the activity threshold are measured from its actual coefficients. -/
theorem small_lift_event_probability (k m : ℕ) (hm : m≤k/2)
    (f g : (ZMod 4)[X]) (hf : f.coeff 0=1) (hg : g.coeff 0=1)
    (b : Fin (k+1) → Bool) (hb : b 0=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (ho : ∀ j ∈ smallSchedule k m hm, j.val ∉ T → ∀ v,
      OddResidues (smallRevealedProducts f g b v j.val j.property.1 j.property.2 (false,false)))
    (E : (Fin (k+1) → Bool) → Prop)
    (hp : ∀ V, E V → ∀ j ∈ smallSchedule k m hm,
      j.val ∉ T → smallTargetPasses f g b V T rpl rph rql rqh j.val)
    (r : ℕ) :
    uniformProbability (fun V => E V ∧
      r≤smallTargetActiveCount f g b V T (smallSchedule k m hm)) ≤ (1/2:ℝ)^r := by
  let coord := factorPrefixCoordinates k m hm
  let js := smallSchedule k m hm
  have hfiber (z : FactorUnused k m) :
      uniformProbability (fun w : Fin m → Bool × Bool =>
        E (coord.symm (w,z)) ∧ r≤smallTargetActiveCount f g b (coord.symm (w,z)) T js) ≤ (1/2:ℝ)^r := by
    let zero : Fin m → Bool × Bool := fun _ => (false,false)
    let base := coord.symm (zero,z)
    let tree := smallPolynomialTree f g b T rpl rph rql rqh js base
    have hs (w : Fin m → Bool × Bool)
        (hw : E (coord.symm (w,z)) ∧ r≤smallTargetActiveCount f g b (coord.symm (w,z)) T js) :
        followsExposure tree (pairRevealWordEquiv k m hm w) ∧
          r≤activeCountExposure tree (pairRevealWordEquiv k m hm w) := by
      let V := coord.symm (w,z)
      have hh := factor_prefix_initial_history k m hm z zero w
      have hfollow := smallTargetTrace_follows f g b V T rpl rph rql rqh js 1
        (smallSchedule_consecutive k m hm)
        (fun j hj hjT => hp V hw.1 j hj hjT) base hh
      have hactivity := smallTargetTrace_activity f g hf hg b V (fun _ => hb)
        T rpl rph rql rqh js 1 (smallSchedule_consecutive k m hm) ho base hh
      have htrace : smallTargetTrace V js=pairRevealWordEquiv k m hm w := by
        rw [smallTargetTrace_prefix_coordinates]
        change pairRevealWordEquiv k m hm (coord (coord.symm (w,z))).1 = _
        rw [coord.apply_symm_apply]
      rw [htrace] at hfollow hactivity
      exact ⟨hfollow,by rw [hactivity]; exact hw.2⟩
    calc
      _ ≤ uniformProbability (fun w : Fin m → Bool × Bool =>
          followsExposure tree (pairRevealWordEquiv k m hm w) ∧
            r≤activeCountExposure tree (pairRevealWordEquiv k m hm w)) := uniformProbability_mono hs
      _ = uniformProbability (fun v => followsExposure tree v ∧ r≤activeCountExposure tree v) :=
        uniformProbability_equiv (pairRevealWordEquiv k m hm)
          (fun v => followsExposure tree v ∧ r≤activeCountExposure tree v)
      _ ≤ (1/2:ℝ)^r := smallPolynomialTree_probability f g hf hg b (fun _ => hb)
        T rpl rph rql rqh js ho base r
  rw [factor_prefix_probability_coordinates k m hm]
  calc
    _ ≤ uniformAverage (fun _ : FactorUnused k m => (1/2:ℝ)^r) := uniformAverage_mono hfiber
    _ = _ := uniformAverage_constant _

#print axioms small_lift_event_probability
end AiMath.Littlewood
