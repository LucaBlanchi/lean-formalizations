module

public import AiMath.LittlewoodSmallLiftProbability
public import AiMath.LittlewoodCompatibleParity

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The factor held fixed need not be longer than the current reveal index.
Parity depends only on the two original binary reductions. -/
theorem smallRevealedProducts_odd_of_fixed {d e : ℕ}
    (a U : Fin d → Bool) (b v : Fin e → Bool)
    (hd : 0<d) (he : 0<e) (ha : a ⟨0,hd⟩=true) (hb : b ⟨0,he⟩=true)
    (j : ℕ) (hj : 0<j) (hje : 2*j<e) (ho : FixedOdd a b j) :
    OddResidues (smallRevealedProducts (endLift a U false) (endLift a U true)
      b v j hj hje (false,false)) := by
  dsimp only [OddResidues, smallRevealedProducts]
  simp only [product_parity_fixed _ _ _ _ hd he ha hb]
  exact ho

lemma smallSchedule_member_bound (k m : ℕ) (hm : m≤k/2)
    (j : SmallRevealIndex (k+1)) (hj : j ∈ smallSchedule k m hm) : j.val≤m := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hj
  have hv := congrArg Subtype.val hi
  have hi' := i.isLt
  dsimp at hv
  omega

/-- Original uniform space of both factor lifts. The first factor is
averaged after applying the single-factor estimate, so fixing it introduces
no counting loss. All parities are derived from compatibility. -/
theorem small_compatible_probability (d k m : ℕ) (hd : 0<d) (hm : m≤k/2)
    (a : Fin d → Bool) (b : Fin (k+1) → Bool)
    (ha : a ⟨0,hd⟩=true) (hb : b 0=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) (r : ℕ) :
    uniformProbability (fun p : (Fin d → Bool) × (Fin (k+1) → Bool) =>
      Nonempty (CompatibleProducts a p.1 b p.2 (d+k+1) T rpl rph rql rqh) ∧
      r≤smallTargetActiveCount (endLift a p.1 false) (endLift a p.1 true)
        b p.2 T (smallSchedule k m hm)) ≤ (1/2:ℝ)^r := by
  by_cases hex : ∃ U V, Nonempty (CompatibleProducts a U b V (d+k+1) T rpl rph rql rqh)
  · obtain ⟨U0,V0,⟨c0⟩⟩ := hex
    have hfixed (j : SmallRevealIndex (k+1)) (hj : j ∈ smallSchedule k m hm) (hjT : j.val ∉ T) :
        FixedOdd a b j.val := by
      have hjm := smallSchedule_member_bound k m hm j hj
      exact c0.fixedOdd hd (Nat.succ_pos k) ha hb j.val (by omega) hjT
    have hsingle (U : Fin d → Bool) :
        uniformProbability (fun V : Fin (k+1) → Bool =>
          Nonempty (CompatibleProducts a U b V (d+k+1) T rpl rph rql rqh) ∧
          r≤smallTargetActiveCount (endLift a U false) (endLift a U true)
            b V T (smallSchedule k m hm)) ≤ (1/2:ℝ)^r := by
      apply small_lift_event_probability k m hm (endLift a U false) (endLift a U true)
        (lowLift_constant a U hd ha) (highLift_constant a U) b hb T rpl rph rql rqh
      · intro j hj hjT v
        exact smallRevealedProducts_odd_of_fixed a U b v hd (Nat.succ_pos k) ha hb
          j.val j.property.1 j.property.2 (hfixed j hj hjT)
      · intro V h j hj hjT
        obtain ⟨c⟩ := h
        have hjm := smallSchedule_member_bound k m hm j hj
        exact c.passes j.val j.property.1 (by omega) hjT
    calc
      _ = uniformAverage (fun U : Fin d → Bool =>
          uniformProbability (fun V : Fin (k+1) → Bool =>
            Nonempty (CompatibleProducts a U b V (d+k+1) T rpl rph rql rqh) ∧
            r≤smallTargetActiveCount (endLift a U false) (endLift a U true)
              b V T (smallSchedule k m hm))) := uniformProbability_product_eq_average _
      _ ≤ uniformAverage (fun _ : Fin d → Bool => (1/2:ℝ)^r) := uniformAverage_mono hsingle
      _ = _ := uniformAverage_constant _
  · calc
      _ ≤ uniformProbability (fun _ : (Fin d → Bool) × (Fin (k+1) → Bool) => False) := by
        apply uniformProbability_mono
        intro p hp
        exact hex ⟨p.1,p.2,hp.1⟩
      _ = 0 := uniformProbability_false
      _ ≤ _ := by positivity

#print axioms small_compatible_probability
end AiMath.Littlewood
