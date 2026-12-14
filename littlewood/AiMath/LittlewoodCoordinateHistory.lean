module

public import AiMath.LittlewoodPrefixCoordinates
public import AiMath.LittlewoodHistoryAdvance

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen

lemma factorPrefixCoordinates_pair_nat (n m : ℕ) (hm : m≤n/2)
    (w : Fin (n+1) → Bool) (i : Fin m) :
    (factorPrefixCoordinates n m hm w).1 i =
      (w ⟨i.val+1,by have := i.isLt; omega⟩,
        w ⟨n-i.val,by omega⟩) := by
  rw [factorPrefixCoordinates_pair]
  apply Prod.ext
  · rfl
  · apply congrArg w
    apply Fin.ext
    simp only [Fin.val_succ, upperWordIndex_val]
    have := i.isLt
    omega

lemma factorPrefixCoordinates_constant (n m : ℕ) (hm : m≤n/2)
    (w : Fin (n+1) → Bool) :
    (factorPrefixCoordinates n m hm w).2.1=w 0 := rfl

lemma unused_fixes_constant (n m : ℕ) (hm : m≤n/2)
    (z : FactorUnused n m) (w : Fin m → Bool × Bool) :
    ((factorPrefixCoordinates n m hm).symm (w,z)) 0 = z.1 := by
  change (factorPrefixCoordinates n m hm
    ((factorPrefixCoordinates n m hm).symm (w,z))).2.1=z.1
  exact congrArg (fun p => p.2.1) ((factorPrefixCoordinates n m hm).apply_symm_apply (w,z))

lemma same_past_one {d : ℕ} (u U : Fin d → Bool) (hd : 0<d)
    (h : u ⟨0,hd⟩=U ⟨0,hd⟩) : SamePast u U 1 := by
  intro i hi
  have hidx : i.val=0 := by have := i.isLt; omega
  have heq : i=⟨0,hd⟩ := Fin.ext hidx
  simpa only [heq] using h

/-- Fixing the unused coordinates fixes the history before the first reveal.
The future opposite pairs are still completely arbitrary. -/
theorem factor_prefix_initial_history (n m : ℕ) (hm : m≤n/2)
    (z : FactorUnused n m) (w w' : Fin m → Bool × Bool) :
    SamePast ((factorPrefixCoordinates n m hm).symm (w,z))
      ((factorPrefixCoordinates n m hm).symm (w',z)) 1 := by
  apply same_past_one _ _ (by omega)
  change ((factorPrefixCoordinates n m hm).symm (w,z)) 0 =
    ((factorPrefixCoordinates n m hm).symm (w',z)) 0
  rw [unused_fixes_constant, unused_fixes_constant]

lemma reveal_space_card (m : ℕ) : Fintype.card (Fin m → FourBits)=16^m := by
  simp [FourBits]

#print axioms factor_prefix_initial_history
#print axioms factorPrefixCoordinates_pair_nat
end AiMath.Littlewood
