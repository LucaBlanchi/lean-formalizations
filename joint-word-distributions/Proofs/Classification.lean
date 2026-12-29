module
public import Proofs.Multiplicity

@[expose] public section
noncomputable section
namespace WordTests
open Finset
open scoped Classical
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {r s : ℕ}

def Matches (G H : Type) [Group G] [Group H] (r : ℕ) :=
  ∀ (Q : Type) [Group Q] [Finite Q], Visible r Q → multiplicity G Q = multiplicity H Q

def piece (w : Words s r) (N : Normal G) (M : Normal H) :=
  if Nonempty (Factor M ≃* Factor N) then coeff N w / multiplicity G (Factor N) else 0

omit [Finite H] in
theorem piece_sum [Fintype (Normal H)] (h : Matches G H r) (w : Words s r) (N : Normal G) :
    ∑ M : Normal H, piece w N M = coeff N w := by
  by_cases hn : coeff N w = 0
  · simp [piece,hn]
  unfold piece
  rw [← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  change (multiplicity H (Factor N) : ℝ) * _ = _
  rw [← h _ (supported _ _ hn),mul_div_cancel₀ _ (by exact_mod_cast (mult_pos N).ne')]

theorem piece_flip (h : Matches G H r) (w : Words s r) (N : Normal G) (M : Normal H) :
    piece w N M = piece w M N := by
  by_cases he : Nonempty (Factor M ≃* Factor N)
  · obtain ⟨e⟩ := he
    unfold piece
    rw [ite_eq_left (show Nonempty (Factor M ≃* Factor N) from ⟨e⟩),
      ite_eq_left (show Nonempty (Factor N ≃* Factor M) from ⟨e.symm⟩),coeff_iso e]
    by_cases hn : coeff N w = 0
    · simp [hn]
    rw [multiplicity_congr H e,h _ (supported _ _ hn)]
  · have hn : ¬Nonempty (Factor N ≃* Factor M) := fun ⟨f⟩ => he ⟨f.symm⟩
    simp [piece,he,hn]

theorem weighted (h : Matches G H r) (w : Words s r) :
    power r G * prob G w = power r H * prob H w := by
  let := Fintype.ofFinite (Normal G)
  let := Fintype.ofFinite (Normal H)
  have hh : Matches H G r := fun Q _ _ hv => (h Q hv).symm
  rw [← coeff_total,← coeff_total,total_sum,total_sum]
  calc
    _ = ∑ N : Normal G, ∑ M : Normal H, piece w N M :=
      sum_congr rfl fun N _ => (piece_sum h w N).symm
    _ = ∑ M : Normal H, ∑ N : Normal G, piece w M N := by
      rw [sum_comm]
      exact sum_congr rfl fun M _ => sum_congr rfl fun N _ => piece_flip h w N M
    _ = _ := sum_congr rfl fun M _ => piece_sum hh w M

theorem sufficient (h : Matches G H r) (w : Words s r) : prob G w = prob H w := by
  have he : power r G = power r H := by
    simpa [prob] using weighted h (1 : Words 0 r)
  apply mul_left_cancel₀ (power_pos r G).ne'
  exact (weighted h w).trans (by rw [he])

theorem classify (hr : 0 < r) :
    (∀ s, ∀ w : Words s r, prob G w = prob H w) ↔ Matches G H r := by
  constructor
  · intro test Q q f hv
    exact mult_of_epi (recover (order_eq hr (test 1)) (fun s _ => test s) hv)
  · exact fun h _ w => sufficient h w

theorem finite_test (same : Nat.card G = Nat.card H) :
    (∀ s ≤ bound G, ∀ w : Words s r, prob G w = prob H w) ↔ Matches G H r := by
  constructor
  · intro test Q q f hv
    exact mult_of_epi (recover same test hv)
  · exact fun h _ _ w => sufficient h w

end WordTests
