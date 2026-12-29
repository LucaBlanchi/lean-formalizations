module

public import Proofs.Digits
public import Proofs.Word
public import Proofs.Matrix
public import Proofs.Rank

@[expose] public noncomputable section

namespace LampKernel

theorem dimension_of_digits {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) (1/8)) :
    HasDimension universalWord (Deck.quotient (bits x)) x := by
  obtain ⟨v,hv,hp,hx⟩ := (Deck.model (bits x)).projection_trace (digits_limit h)
  exact ⟨v, (Deck.word_kernel _ _).mpr hv, fun w hw => hp w ((Deck.word_kernel _ _).mp hw), hx⟩

end LampKernel
