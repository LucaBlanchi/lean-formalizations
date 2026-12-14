module

public import AiMath.LittlewoodSignWordCoordinates
public import OdlyzkoPoonen.Polynomial.PairedWordSum

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Finite sign algebra for the two opposite twisting choices. -/
theorem opposite_twist_pair_identity : ∀ s l r l' r' c d : Bool,
    c≠d → bitValue l+bitValue r=bitValue l'+bitValue r' →
    sign (if s && c then !l else l)+sign s*sign (if s && d then !r else r)=
      sign (if s && c then !l' else l')+sign s*sign (if s && d then !r' else r') := by decide

/-- Twisting one member of each opposite pair transfers ordinary bit-pair
sum invariance to the signed sums needed by P+P†. The central index, if any,
is treated explicitly. -/
theorem signTwist_pair_sum_eq {m : ℕ} (s : Bool) (v w : Fin m → Bool) (i : Fin m)
    (h : bitValue (v i)+bitValue (v i.rev)=bitValue (w i)+bitValue (w i.rev)) :
    sign (signTwist s v i)+sign s*sign (signTwist s v i.rev)=
      sign (signTwist s w i)+sign s*sign (signTwist s w i.rev) := by
  by_cases hl : i.val<m/2
  · by_cases hr : i.rev.val<m/2
    · have hrev := Fin.val_rev i
      have hib := i.isLt
      omega
    · have hf : decide (i.rev.val<m/2)≠decide (i.val<m/2) := by simp only [hl,hr,decide_false,decide_true]; decide
      simpa only [signTwist,Fin.rev_rev] using
        opposite_twist_pair_identity s (v i) (v i.rev) (w i) (w i.rev) _ _ hf h
  · by_cases hr : i.rev.val<m/2
    · have hf : decide (i.rev.val<m/2)≠decide (i.val<m/2) := by simp only [hl,hr,decide_false,decide_true]; decide
      simpa only [signTwist,Fin.rev_rev] using
        opposite_twist_pair_identity s (v i) (v i.rev) (w i) (w i.rev) _ _ hf h
    · have heq : i.rev=i := by
        apply Fin.ext
        rw [Fin.val_rev]
        rw [Fin.val_rev] at hr
        have hib := i.isLt
        omega
      rw [heq] at h
      have hbits : v i=w i := bitValue_injective (by omega)
      simp only [signTwist,heq,hbits]

/-- The selected unequal-pair masks used by the external adaptive counting
argument also preserve the signed opposite sums after the twist. -/
theorem assembled_signed_pair_sum_eq {m : ℕ} (s : Bool)
    (u v c : Fin (m/2) → Bool) (z : Fin (m%2) → Bool)
    (hfixed : ∀ j, c j=false → u j=v j) (i : Fin m) :
    sign (signTwist s (assembleOppositeWord u c z) i)+
        sign s*sign (signTwist s (assembleOppositeWord u c z) i.rev)=
      sign (signTwist s (assembleOppositeWord v c z) i)+
        sign s*sign (signTwist s (assembleOppositeWord v c z) i.rev) :=
  signTwist_pair_sum_eq s _ _ i (assembleOppositeWord_pair_sum_eq u v c z hfixed i)

#print axioms assembled_signed_pair_sum_eq
end AiMath.Littlewood
