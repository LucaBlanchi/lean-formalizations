module

public import AiMath.LittlewoodTargetPaths
public import AiMath.LittlewoodCoordinateHistory

@[expose] public section

namespace AiMath.Littlewood

/-- The schedule j=1,...,m stops strictly before both middle coefficients. -/
def revealSchedule (d e m : ℕ) (hd : 2*m<d) (he : 2*m<e) :
    List (RevealIndex d e) :=
  List.ofFn (fun i : Fin m => ⟨i.val+1,by have := i.isLt; omega⟩)

lemma revealSchedule_length (d e m : ℕ) (hd : 2*m<d) (he : 2*m<e) :
    (revealSchedule d e m hd he).length=m := by
  exact List.length_ofFn

lemma consecutive_ofFn {d e m : ℕ} (f : Fin m → RevealIndex d e) (s : ℕ)
    (hf : ∀ i, (f i).val=s+i.val) : ConsecutiveFrom s (List.ofFn f) := by
  induction m generalizing s with
  | zero => simp [ConsecutiveFrom]
  | succ m ih =>
    rw [List.ofFn_succ]
    constructor
    · simpa using hf 0
    · apply ih (fun i => f i.succ) (s+1)
      intro i
      simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i.val] using hf i.succ

lemma revealSchedule_consecutive (d e m : ℕ) (hd : 2*m<d) (he : 2*m<e) :
    ConsecutiveFrom 1 (revealSchedule d e m hd he) := by
  apply consecutive_ofFn
  intro i
  dsimp
  omega

lemma targetTrace_get {d e : ℕ} (U : Fin d → Bool) (V : Fin e → Bool)
    (T : Finset ℕ) (js : List (RevealIndex d e))
    (i : Fin (js.map (revealCap T)).length) :
    targetTrace U V T js i = fourBitsEquiv.symm
      (targetBits U V (js[i.val]'(by simpa using i.isLt))) := by
  induction js with
  | nil => exact Fin.elim0 i
  | cons j js ih =>
    refine Fin.cases ?_ (fun l => ?_) i
    · rfl
    · simpa only [targetTrace, Fin.cons_succ, Fin.val_succ, List.getElem_cons_succ] using ih l

lemma liftPairCoordinates_pair_nat (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (U : Fin (n+1) → Bool) (V : Fin (k+1) → Bool) (i : Fin m) :
    (liftPairCoordinates n k m hn hk (U,V)).1 i =
      (U ⟨i.val+1,by have := i.isLt; omega⟩, U ⟨n-i.val,by omega⟩,
       V ⟨i.val+1,by have := i.isLt; omega⟩, V ⟨k-i.val,by omega⟩) := by
  change (((factorPrefixCoordinates n m hn U).1 i).1,
    ((factorPrefixCoordinates n m hn U).1 i).2,
    ((factorPrefixCoordinates k m hk V).1 i).1,
    ((factorPrefixCoordinates k m hk V).1 i).2) = _
  rw [factorPrefixCoordinates_pair_nat, factorPrefixCoordinates_pair_nat]

#print axioms revealSchedule_consecutive
#print axioms targetTrace_get
#print axioms liftPairCoordinates_pair_nat
end AiMath.Littlewood
