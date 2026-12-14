module

public import AiMath.LittlewoodSmallTransport

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

lemma smallSchedule_values (k m : ℕ) (hm : m≤k/2) :
    (smallSchedule k m hm).map Subtype.val=List.range' 1 m := by
  apply List.ext_getElem
  · simp only [List.length_map, smallSchedule_length, List.length_range']
  · intro i h1 h2
    rw [List.getElem_map, smallSchedule_get k m hm i
      (by simpa only [List.length_map,smallSchedule_length] using h1)]
    simp [Nat.add_comm]

lemma smallSchedule_values_finset (k m : ℕ) (hm : m≤k/2) :
    ((smallSchedule k m hm).map Subtype.val).toFinset=Finset.Icc 1 m := by
  rw [smallSchedule_values]
  ext i
  simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
  omega

/-- The selected list visits each exposed coefficient index exactly once. -/
theorem smallSchedule_filter_card (k m : ℕ) (hm : m≤k/2) (p : ℕ → Bool) :
    ((smallSchedule k m hm).filter (fun j => p j.val)).length =
      ((Finset.Icc 1 m).filter (fun j => p j)).card := by
  have hnd : ((smallSchedule k m hm).map Subtype.val).Nodup := by
    rw [smallSchedule_values]
    exact List.nodup_range'
  have heq : (((smallSchedule k m hm).filter (fun j => p j.val)).map Subtype.val) =
      ((smallSchedule k m hm).map Subtype.val).filter p := by
    simp only [List.filter_map, Function.comp_def]
  calc
    _ = ((((smallSchedule k m hm).filter (fun j => p j.val)).map Subtype.val)).length := by
      rw [List.length_map]
    _ = (((smallSchedule k m hm).map Subtype.val).filter p).length := congrArg List.length heq
    _ = ((((smallSchedule k m hm).map Subtype.val).filter p).toFinset).card :=
      (List.toFinset_card_of_nodup (hnd.filter _)).symm
    _ = _ := by rw [List.toFinset_filter, smallSchedule_values_finset]

#print axioms smallSchedule_filter_card
end AiMath.Littlewood
