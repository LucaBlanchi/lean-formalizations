module

public import AiMath.LittlewoodCompatibleParity
public import AiMath.LittlewoodDenseProbability

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped Classical

/-- The fixed-prescription bound without an extra oddness premise. If there
is a compatible realization, it supplies the fixed parities needed by the
tree; if there is none, the event is empty. The probability is still taken
on the full original uniform space, never conditioned on compatibility. -/
theorem dense_compatible_probability (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (a : Fin (n+1) → Bool) (b : Fin (k+1) → Bool)
    (ha : a 0=true) (hb : b 0=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8) :
    uniformProbability (fun p : (Fin (n+1) → Bool) × (Fin (k+1) → Bool) =>
      Nonempty (CompatibleProducts a p.1 b p.2 (n+k+2) T rpl rph rql rqh)) ≤
      (3/4:ℝ)^((denseSchedule n k m hn hk).filter (fun j => j.val ∉ T)).length := by
  by_cases hex : ∃ U V, Nonempty (CompatibleProducts a U b V (n+k+2) T rpl rph rql rqh)
  · obtain ⟨U,V,⟨c⟩⟩ := hex
    apply compatible_products_probability n k m hn hk a b ha hb T rpl rph rql rqh
    intro j hj hjT
    have hjm := denseSchedule_member_bound n k m hn hk j hj
    exact c.fixedOdd (Nat.succ_pos n) (Nat.succ_pos k) ha hb j.val (by omega) hjT
  · calc
      _ ≤ uniformProbability (fun _ : (Fin (n+1) → Bool) × (Fin (k+1) → Bool) => False) := by
        apply uniformProbability_mono
        intro p hp
        exact hex ⟨p.1,p.2,hp⟩
      _ = 0 := uniformProbability_false
      _ ≤ _ := by positivity

#print axioms dense_compatible_probability
end AiMath.Littlewood
