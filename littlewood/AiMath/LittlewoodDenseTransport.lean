module

public import AiMath.LittlewoodRevealSchedule
public import AiMath.LittlewoodPolynomialProbability
public import AiMath.LittlewoodIntegralTest

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped Classical

abbrev denseSchedule (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2) :=
  revealSchedule (n+1) (k+1) m (by omega) (by omega)

lemma denseSchedule_length (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2) :
    (denseSchedule n k m hn hk).length=m := revealSchedule_length _ _ _ _ _

lemma denseSchedule_get (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (r : ℕ) (hr : r<m) :
    (denseSchedule n k m hn hk)[r]'(by rw [denseSchedule_length]; exact hr) =
      (⟨r+1,by omega⟩ : RevealIndex (n+1) (k+1)) := by
  exact List.getElem_ofFn (by simpa only [List.length_ofFn] using hr)

/-- The uniform word of four-bit choices is exactly the word of Fin 16
choices used by the polynomial tree, including its length transport. -/
noncomputable def revealWordEquiv (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (T : Finset ℕ) : (Fin m → FourBits) ≃
      (Fin ((denseSchedule n k m hn hk).map (revealCap T)).length → Fin 16) where
  toFun w := fun i => fourBitsEquiv.symm (w ⟨i.val,by
    simpa only [List.length_map, denseSchedule_length] using i.isLt⟩)
  invFun v := fun i => fourBitsEquiv (v ⟨i.val,by
    simpa only [List.length_map, denseSchedule_length] using i.isLt⟩)
  left_inv w := by
    funext i
    exact fourBitsEquiv.apply_symm_apply (w i)
  right_inv v := by
    funext i
    exact fourBitsEquiv.symm_apply_apply (v i)

/-- The actual target trace in the tree is the forward coordinate word of
the original pair of factor lifts. -/
theorem targetTrace_dense_coordinates (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (T : Finset ℕ) (U : Fin (n+1) → Bool) (V : Fin (k+1) → Bool) :
    targetTrace U V T (denseSchedule n k m hn hk) =
      revealWordEquiv n k m hn hk T ((liftPairCoordinates n k m hn hk (U,V)).1) := by
  funext i
  rw [targetTrace_get]
  change fourBitsEquiv.symm (targetBits U V
    ((denseSchedule n k m hn hk)[i.val]'(by
      simpa only [List.length_map] using i.isLt))) =
    fourBitsEquiv.symm ((liftPairCoordinates n k m hn hk (U,V)).1
      ⟨i.val,by simpa only [List.length_map, denseSchedule_length] using i.isLt⟩)
  apply congrArg fourBitsEquiv.symm
  rw [liftPairCoordinates_pair_nat]
  rw [denseSchedule_get n k m hn hk i.val
    (by simpa only [List.length_map, denseSchedule_length] using i.isLt)]
  dsimp only [targetBits]
  have hnidx : n+1-(i.val+1)=n-i.val := by omega
  have hkidx : k+1-(i.val+1)=k-i.val := by omega
  simp only [hnidx,hkidx]

/-- All words in one unused-coordinate fiber have the same initial past. -/
theorem coordinate_fiber_initial_history (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (z : FactorUnused n m × FactorUnused k m) (w w' : Fin m → FourBits) :
    SamePast ((liftPairCoordinates n k m hn hk).symm (w,z)).1
      ((liftPairCoordinates n k m hn hk).symm (w',z)).1 1 ∧
    SamePast ((liftPairCoordinates n k m hn hk).symm (w,z)).2
      ((liftPairCoordinates n k m hn hk).symm (w',z)).2 1 := by
  constructor
  · exact factor_prefix_initial_history n m hn z.1 _ _
  · exact factor_prefix_initial_history k m hk z.2 _ _

#print axioms targetTrace_dense_coordinates
#print axioms coordinate_fiber_initial_history
end AiMath.Littlewood
