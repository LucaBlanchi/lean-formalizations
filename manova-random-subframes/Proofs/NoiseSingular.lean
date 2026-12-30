module

public import Proofs.NoiseMain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

omit [DecidableEq κ] in
theorem duplicate (F : Matrix κ ι ℂ) (h : ∃ i j, i≠j ∧ ∀ l, F l i = F l j)
    (k : ℕ) (hk : 2 ≤ k) (hn : k ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card=k ∧ (gram F S).det=0 := by
  obtain ⟨i,j,hij,he⟩ := h
  obtain ⟨S,hs,_,hc⟩ := exists_subsuperset_card_eq (subset_univ ({i,j}:Finset ι))
    (show ({i,j}:Finset ι).card ≤ k by simpa [hij]) (by rwa [card_univ])
  let a : S := ⟨i,hs (by simp)⟩
  let b : S := ⟨j,hs (by simp)⟩
  have hh : a≠b := fun hab => hij (congrArg Subtype.val hab)
  refine ⟨S,hc,det_zero_of_column_eq hh (fun l => ?_)⟩
  rw [gram_entry,gram_entry]
  simp [a,b,Matrix.mul_apply,he]


end Noise

end ManovaMoments
