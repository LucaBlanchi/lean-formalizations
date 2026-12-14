module

public import AiMath.LittlewoodDenseTransport

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

lemma denseSchedule_values (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2) :
    (denseSchedule n k m hn hk).map Subtype.val=List.range' 1 m := by
  apply List.ext_getElem
  · simp only [List.length_map, denseSchedule_length, List.length_range']
  · intro i h1 h2
    rw [List.getElem_map, denseSchedule_get n k m hn hk i
      (by simpa only [List.length_map,denseSchedule_length] using h1)]
    simp [Nat.add_comm]

lemma denseSchedule_values_finset (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2) :
    ((denseSchedule n k m hn hk).map Subtype.val).toFinset=Finset.Icc 1 m := by
  rw [denseSchedule_values]
  ext i
  simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
  omega

/-- The selected list visits each exposed coefficient index exactly once. -/
theorem denseSchedule_filter_card (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2) (p : ℕ → Bool) :
    ((denseSchedule n k m hn hk).filter (fun j => p j.val)).length =
      ((Finset.Icc 1 m).filter (fun j => p j)).card := by
  have hnd : ((denseSchedule n k m hn hk).map Subtype.val).Nodup := by
    rw [denseSchedule_values]
    exact List.nodup_range'
  have heq : (((denseSchedule n k m hn hk).filter (fun j => p j.val)).map Subtype.val) =
      ((denseSchedule n k m hn hk).map Subtype.val).filter p := by
    simp only [List.filter_map, Function.comp_def]
  calc
    _ = ((((denseSchedule n k m hn hk).filter (fun j => p j.val)).map Subtype.val)).length := by
      rw [List.length_map]
    _ = (((denseSchedule n k m hn hk).map Subtype.val).filter p).length := congrArg List.length heq
    _ = ((((denseSchedule n k m hn hk).map Subtype.val).filter p).toFinset).card :=
      (List.toFinset_card_of_nodup (hnd.filter _)).symm
    _ = _ := by rw [List.toFinset_filter, denseSchedule_values_finset]

theorem denseSchedule_good_count (n k m : ℕ) (hn : m≤n/2) (hk : m≤k/2)
    (T : Finset ℕ) (s : ℕ) (hT : T.card≤s) :
    m-s ≤ ((denseSchedule n k m hn hk).filter (fun j => j.val∉T)).length := by
  have he := denseSchedule_filter_card n k m hn hk (fun j => decide (j∉T))
  have hf : ((Finset.Icc 1 m).filter (fun j => decide (j∉T)))=Finset.Icc 1 m \ T := by
    ext j
    simp
  rw [hf] at he
  have hc := Finset.card_le_card_sdiff_add_card (s:=Finset.Icc 1 m) (t:=T)
  simp only [Nat.card_Icc] at hc
  omega

#print axioms denseSchedule_good_count
end AiMath.Littlewood
