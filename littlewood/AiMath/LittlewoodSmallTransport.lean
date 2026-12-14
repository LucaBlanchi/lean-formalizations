module

public import AiMath.LittlewoodSmallTargetPaths
public import AiMath.LittlewoodCoordinateHistory

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen

abbrev smallSchedule (k m : ℕ) (hm : m≤k/2) : List (SmallRevealIndex (k+1)) :=
  List.ofFn (fun i : Fin m => ⟨i.val+1,by have := i.isLt; omega⟩)

lemma smallSchedule_length (k m : ℕ) (hm : m≤k/2) :
    (smallSchedule k m hm).length=m := List.length_ofFn

lemma smallSchedule_get (k m : ℕ) (hm : m≤k/2) (r : ℕ) (hr : r<m) :
    (smallSchedule k m hm)[r]'(by rw [smallSchedule_length]; exact hr) =
      (⟨r+1,by omega⟩ : SmallRevealIndex (k+1)) := by
  exact List.getElem_ofFn (by simpa only [List.length_ofFn] using hr)

lemma small_consecutive_ofFn {e m : ℕ} (f : Fin m → SmallRevealIndex e) (s : ℕ)
    (hf : ∀ i, (f i).val=s+i.val) : SmallConsecutiveFrom s (List.ofFn f) := by
  induction m generalizing s with
  | zero => simp [SmallConsecutiveFrom]
  | succ m ih =>
    rw [List.ofFn_succ]
    constructor
    · simpa using hf 0
    · apply ih (fun i => f i.succ) (s+1)
      intro i
      simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val] using hf i.succ

lemma smallSchedule_consecutive (k m : ℕ) (hm : m≤k/2) :
    SmallConsecutiveFrom 1 (smallSchedule k m hm) := by
  apply small_consecutive_ofFn
  intro i
  dsimp
  omega

lemma smallTargetTrace_get {e : ℕ} (V : Fin e → Bool) (js : List (SmallRevealIndex e))
    (i : Fin js.length) :
    smallTargetTrace V js i=pairBitsEquiv.symm (smallTargetBits V (js[i.val])) := by
  induction js with
  | nil => exact Fin.elim0 i
  | cons j js ih =>
    refine Fin.cases ?_ (fun l => ?_) i
    · rfl
    · simpa only [smallTargetTrace, Fin.cons_succ, Fin.val_succ, List.getElem_cons_succ] using ih l

noncomputable def pairRevealWordEquiv (k m : ℕ) (hm : m≤k/2) :
    (Fin m → Bool × Bool) ≃ (Fin (smallSchedule k m hm).length → Fin 4) where
  toFun w := fun i => pairBitsEquiv.symm (w ⟨i.val,by simpa only [smallSchedule_length] using i.isLt⟩)
  invFun v := fun i => pairBitsEquiv (v ⟨i.val,by simpa only [smallSchedule_length] using i.isLt⟩)
  left_inv w := by funext i; exact pairBitsEquiv.apply_symm_apply (w i)
  right_inv v := by funext i; exact pairBitsEquiv.symm_apply_apply (v i)

theorem smallTargetTrace_prefix_coordinates (k m : ℕ) (hm : m≤k/2)
    (V : Fin (k+1) → Bool) :
    smallTargetTrace V (smallSchedule k m hm) =
      pairRevealWordEquiv k m hm ((factorPrefixCoordinates k m hm V).1) := by
  funext i
  rw [smallTargetTrace_get]
  change pairBitsEquiv.symm (smallTargetBits V ((smallSchedule k m hm)[i.val])) =
    pairBitsEquiv.symm ((factorPrefixCoordinates k m hm V).1
      ⟨i.val,by simpa only [smallSchedule_length] using i.isLt⟩)
  apply congrArg pairBitsEquiv.symm
  rw [factorPrefixCoordinates_pair_nat, smallSchedule_get k m hm i.val
    (by simpa only [smallSchedule_length] using i.isLt)]
  dsimp only [smallTargetBits]
  have hidx : k+1-(i.val+1)=k-i.val := by omega
  simp only [hidx]

/-- The factor-lift distribution is the average of the complete uniform
opposite-pair distributions over all unused coordinates. -/
theorem factor_prefix_probability_coordinates (k m : ℕ) (hm : m≤k/2)
    (E : (Fin (k+1) → Bool) → Prop) :
    uniformProbability E =
      uniformAverage (fun z : FactorUnused k m =>
        uniformProbability (fun w : Fin m → Bool × Bool =>
          E ((factorPrefixCoordinates k m hm).symm (w,z)))) := by
  calc
    uniformProbability E = uniformProbability (fun p =>
      E ((factorPrefixCoordinates k m hm).symm p)) :=
      (uniformProbability_equiv (factorPrefixCoordinates k m hm).symm E).symm
    _ = _ := by
      rw [← uniformProbability_equiv (Equiv.prodComm _ _)
        (fun p => E ((factorPrefixCoordinates k m hm).symm p))]
      exact uniformProbability_product_eq_average
        (fun z w => E ((factorPrefixCoordinates k m hm).symm (w,z)))

#print axioms smallTargetTrace_prefix_coordinates
#print axioms factor_prefix_probability_coordinates
end AiMath.Littlewood
