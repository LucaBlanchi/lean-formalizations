module

public import AiMath.LittlewoodFinitePrescriptions
public import AiMath.LittlewoodColoredSparseCount

@[expose] public section

namespace AiMath.Littlewood
open scoped BigOperators Classical

/-- A position is absent or carries all four residues modulo eight. This
finite index space counts the actual data needed by the four-array API. -/
abbrev WindowPrescription (N : ℕ) := Fin (N+1) → Option (Fin 4 → ZMod 8)

noncomputable def windowExceptionSet {N : ℕ} (w : WindowPrescription N) : Finset ℕ :=
  ((Finset.univ : Finset (Fin (N+1))).filter (fun j => (w j).isSome)).image Fin.val

noncomputable def windowResidue {N : ℕ} (w : WindowPrescription N) (i : Fin 4) (j : ℕ) : ZMod 8 :=
  if h : j<N+1 then ((w ⟨j,h⟩).getD (fun _ => 0)) i else 0

noncomputable def encodeWindowPrescription (N : ℕ) (T : Finset ℕ)
    (r : FiniteFourPrescription T) : WindowPrescription N :=
  fun j => if h : j.val∈T then some (fun i => r i ⟨j.val,h⟩) else none

theorem windowExceptionSet_le_window {N : ℕ} (w : WindowPrescription N) :
    windowExceptionSet w ⊆ Finset.range (N+1) := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_range.mpr i.isLt

theorem windowExceptionSet_card {N : ℕ} (w : WindowPrescription N) :
    (windowExceptionSet w).card=∑ j, optionActivity (w j) := by
  rw [windowExceptionSet,Finset.card_image_of_injective _ Fin.val_injective]
  have he (j : Fin (N+1)) : optionActivity (w j)=(if (w j).isSome then 1 else 0) := by
    cases w j <;> rfl
  simp only [he,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
    nsmul_eq_mul,mul_one,Nat.cast_id]

theorem encodeWindowPrescription_set (N : ℕ) (T : Finset ℕ)
    (hT : T⊆Finset.range (N+1)) (r : FiniteFourPrescription T) :
    windowExceptionSet (encodeWindowPrescription N T r)=T := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hs := (Finset.mem_filter.mp hi).2
    by_contra hn
    simp [encodeWindowPrescription,hn] at hs
  · intro hj
    have hjN := Finset.mem_range.mp (hT hj)
    apply Finset.mem_image.mpr
    refine ⟨⟨j,hjN⟩,?_,rfl⟩
    simp [encodeWindowPrescription,hj]

theorem encodeWindowPrescription_residue (N : ℕ) (T : Finset ℕ)
    (hT : T⊆Finset.range (N+1)) (r : FiniteFourPrescription T) (i : Fin 4) :
    windowResidue (encodeWindowPrescription N T r) i=extendFinitePrescription T (r i) := by
  funext j
  by_cases hj : j<N+1
  · by_cases hjT : j∈T <;> simp [windowResidue,encodeWindowPrescription,extendFinitePrescription,hj,hjT]
  · have hjT : j∉T := fun h => hj (Finset.mem_range.mp (hT h))
    simp [windowResidue,extendFinitePrescription,hj,hjT]

/-- All four residue arrays are counted, so the color count is 8^4=4096.
No independence of their entries is assumed for compatible factorizations. -/
theorem windowPrescription_count (N s : ℕ) (y : ℝ) (hy : 0<y) (hy1 : y≤1) :
    (Nat.card {w : WindowPrescription N // (windowExceptionSet w).card≤s}:ℝ)*y^s ≤
      (1+4096*y)^(N+1) := by
  have h := colored_sparse_word_count (ι:=Fin (N+1)) (α:=Fin 4 → ZMod 8) s y hy hy1
  simpa only [← windowExceptionSet_card,Fintype.card_fin,Fintype.card_fun,ZMod.card,
    Nat.reducePow,Nat.cast_ofNat] using h

#print axioms windowPrescription_count
end AiMath.Littlewood
