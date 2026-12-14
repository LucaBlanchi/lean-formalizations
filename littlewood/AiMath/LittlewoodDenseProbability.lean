module

public import AiMath.LittlewoodDenseTransport
public import AiMath.LittlewoodCompatibleProducts

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped Classical

lemma uniformAverage_constant {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAverage (fun _ : α => c)=c := by
  have hn : (Fintype.card α : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformAverage, nsmul_eq_mul, hn]

/-- Transfer the tree estimate to the original uniform factor-lift space.
The event may be any event implying the actual coefficient tests; it is not
used to condition the distribution of any revealed or unused bit. -/
theorem dense_event_probability (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (a : Fin (n+1) → Bool) (b : Fin (k+1) → Bool)
    (ha : a 0=true) (hb : b 0=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (ho : ∀ j ∈ denseSchedule n k m hn hk, j.val ∉ T → FixedOdd a b j.val)
    (E : ((Fin (n+1) → Bool) × (Fin (k+1) → Bool)) → Prop)
    (hp : ∀ U V, E (U,V) → ∀ j ∈ denseSchedule n k m hn hk,
      j.val ∉ T → targetPasses a U b V T rpl rph rql rqh j.val) :
    uniformProbability E ≤
      (3/4:ℝ)^((denseSchedule n k m hn hk).filter (fun j => j.val ∉ T)).length := by
  let coord := liftPairCoordinates n k m hn hk
  let js := denseSchedule n k m hn hk
  let C : ℝ := (3/4)^((js.filter (fun j => j.val ∉ T)).length)
  have hfiber (z : FactorUnused n m × FactorUnused k m) :
      uniformProbability (fun w : Fin m → FourBits => E (coord.symm (w,z))) ≤ C := by
    let zero : Fin m → FourBits := fun _ => (false,false,false,false)
    let base := coord.symm (zero,z)
    let tree := polynomialTree a b T rpl rph rql rqh js base.1 base.2
    have hs (w : Fin m → FourBits) (hw : E (coord.symm (w,z))) :
        follows tree (revealWordEquiv n k m hn hk T w) := by
      let p := coord.symm (w,z)
      have hh := coordinate_fiber_initial_history n k m hn hk z zero w
      have hf := targetTrace_follows a p.1 b p.2 T rpl rph rql rqh js 1
        (revealSchedule_consecutive _ _ _ _ _)
        (fun j hj hjT => hp p.1 p.2 hw j hj hjT) base.1 base.2 hh.1 hh.2
      have htrace : targetTrace p.1 p.2 T js=revealWordEquiv n k m hn hk T w := by
        rw [targetTrace_dense_coordinates]
        change revealWordEquiv n k m hn hk T (coord (coord.symm (w,z))).1 = _
        rw [coord.apply_symm_apply]
      rw [htrace] at hf
      exact hf
    calc
      _ ≤ uniformProbability (fun w : Fin m → FourBits =>
          follows tree (revealWordEquiv n k m hn hk T w)) := uniformProbability_mono hs
      _ = uniformProbability (fun v => follows tree v) :=
        uniformProbability_equiv (revealWordEquiv n k m hn hk T) (fun v => follows tree v)
      _ ≤ C := polynomialTree_probability_three_quarters a b
        (fun _ => ha) (fun _ => hb) T rpl rph rql rqh js ho base.1 base.2
  rw [liftPair_probability_coordinates n k m hn hk]
  calc
    _ ≤ uniformAverage (fun _ : FactorUnused n m × FactorUnused k m => C) :=
      uniformAverage_mono hfiber
    _ = C := uniformAverage_constant C

lemma denseSchedule_member_bound (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (j : RevealIndex (n+1) (k+1)) (hj : j ∈ denseSchedule n k m hn hk) : j.val≤m := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hj
  have hv := congrArg Subtype.val hi
  have hi' := i.isLt
  dsimp at hv
  omega

/-- Fixed exceptional prescriptions and an actual compatible integral
realization have exponentially small probability in the full lift space. -/
theorem compatible_products_probability (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (a : Fin (n+1) → Bool) (b : Fin (k+1) → Bool)
    (ha : a 0=true) (hb : b 0=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (ho : ∀ j ∈ denseSchedule n k m hn hk, j.val ∉ T → FixedOdd a b j.val) :
    uniformProbability (fun p : (Fin (n+1) → Bool) × (Fin (k+1) → Bool) =>
      Nonempty (CompatibleProducts a p.1 b p.2 (n+k+2) T rpl rph rql rqh)) ≤
      (3/4:ℝ)^((denseSchedule n k m hn hk).filter (fun j => j.val ∉ T)).length := by
  apply dense_event_probability n k m hn hk a b ha hb T rpl rph rql rqh ho
  intro U V h j hj hjT
  obtain ⟨c⟩ := h
  have hjm := denseSchedule_member_bound n k m hn hk j hj
  exact c.passes j.val j.property.1 (by omega) hjT

#print axioms dense_event_probability
#print axioms compatible_products_probability
end AiMath.Littlewood
