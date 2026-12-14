module

public import AiMath.QuantumHammingRadialCoefficients

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
attribute [local instance] Classical.propDecidable

 theorem color_card_total {n : ℕ} (x : Cube n) :
    (colorSet x false).card+(colorSet x true).card=n := by
  have h:=Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun i : Fin n=>x i=false)
  have he : (Finset.univ.filter (fun i : Fin n=>¬x i=false))=colorSet x true := by
    ext i
    cases hx : x i <;> simp [colorSet,hx]
  rw [he] at h
  simpa only [colorSet,Finset.card_univ,Fintype.card_fin] using h

 theorem radial_twice_size_le {n j : ℕ} (x : Cube n)
    (hj : j≤min (colorSet x false).card (colorSet x true).card) : 2*j≤n := by
  have ht:=color_card_total x
  have h0:=le_trans hj (min_le_left _ _)
  have h1:=le_trans hj (min_le_right _ _)
  omega

 theorem radial_remaining_pos {n j : ℕ} (x : Cube n)
    (hj : j<min (colorSet x false).card (colorSet x true).card) : 0<n-2*j := by
  have ht:=color_card_total x
  have h0:=lt_of_lt_of_le hj (min_le_left _ _)
  have h1:=lt_of_lt_of_le hj (min_le_right _ _)
  omega

 theorem matchingLayerFullState_apply (n j : ℕ) (x : Cube n) (M : Matching n) :
    (matchingLayerFullState n j x).ofLp M=
      if M.val.card=j then ((hWeight x M/Real.sqrt (Lambda n j x):ℝ):ℂ) else 0 := by
  unfold matchingLayerFullState
  split_ifs with hM
  · exact agz_extend_apply_emb (matchingLayerEmbedding n j) (matchingLayerState n j x) ⟨M,hM⟩
  · apply AiMath.QuantumAGZCompat.extendByZero_apply_eq_zero
    rintro ⟨N,he⟩
    apply hM
    have he' : N.val=M :=he
    simpa only [he'] using N.property

#print axioms matchingLayerFullState_apply
#print axioms radial_remaining_pos
end AiMath.Quantum.Hamming
