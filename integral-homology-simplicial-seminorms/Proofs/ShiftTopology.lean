module

public import Proofs.ShiftSpec

@[expose] public section

namespace ZeroSeminorm.Encoding

open Finset
variable {D : Data} {x : Point}

theorem continuous_primary (t : ℤ) (i : ℕ) : Continuous (fun x => primary x t i) :=
  ((continuous_apply i).comp (continuous_apply t)).fst

theorem continuous_height (t : ℤ) (i : ℕ) : Continuous (fun x => height x t i) :=
  ((continuous_apply i).comp (continuous_apply t)).snd

theorem continuous_dot (v : Rows) (j : ℕ) (t : ℤ) :
    Continuous (fun x => dot v j (primary x t)) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_primary t i))

theorem closed_valid (t : ℤ) (j : ℕ) : IsClosed {x | valid D x t j} :=
  (isClosed_le (continuous_primary t j).abs continuous_const).inter
    ((isClosed_le (continuous_height t j).abs continuous_const).inter
      (isClosed_eq ((continuous_height (t+1) j).sub (continuous_height t j))
        (continuous_dot D.r j t)))

theorem closed_bound (j : ℕ) (a b : ℤ) : IsClosed {x | bound D x j a b} :=
  isClosed_le (continuous_const.mul
    (continuous_finsetSum (Ico a b) (fun t _ => continuous_dot D.u j t)).abs) continuous_const

theorem closed_all {α β : Type} [TopologicalSpace α] {p : α → β → Prop}
    (h : ∀ b, IsClosed {x | p x b}) : IsClosed {x | ∀ b, p x b} := by
  rw [Set.ofPred_forall];exact isClosed_iInter h

theorem closed (D : Data) : IsClosed (space D) := by
  apply IsClosed.inter
  · exact closed_all (fun t => closed_all (closed_valid t))
  · exact closed_all (fun j => closed_all fun a => closed_all fun b => by
      by_cases h : a ≤ b
      · simpa only [h,true_implies] using (closed_bound (D:=D) j a b)
      · simp [h])

theorem compact (D : Data) : IsCompact (space D) := by
  let box (j : ℕ) := Set.Icc (-(D.R j:ℤ)) (D.R j:ℤ) ×ˢ
    Set.Icc (-(margin D D.r j)) (margin D D.r j)
  have hc : IsCompact {x : Point | ∀ t j, x t j ∈ box j} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc.prod isCompact_Icc))
  exact hc.of_isClosed_subset (closed D) (fun x hx t j =>
    ⟨abs_le.mp (hx.1 t j).1,abs_le.mp (hx.1 t j).2.1⟩)

theorem shift_mem (hx : x ∈ space D) (k : ℤ) : shift k x ∈ space D := by
  constructor
  · intro t j
    have H := hx.1 (t+k) j
    refine ⟨H.1,H.2.1,?_⟩
    change height x (t+1+k) j - height x (t+k) j = _
    rw [add_right_comm t 1 k]
    exact H.2.2
  · intro j a b hab
    have he : ∑ t ∈ Ico a b, dot D.u j (primary (shift k x) t) =
        ∑ t ∈ Ico (a+k) (b+k), dot D.u j (primary x t) := by
      apply sum_bij' (fun t _ => t+k) (fun t _ => t-k) <;>
        intros <;> first | rfl | simp_all only [mem_Ico];omega
    have H := hx.2 j _ _ (add_le_add_left hab k)
    rw [bound,add_sub_add_right_eq_sub] at H
    rw [bound,he];exact H

def advance (D : Data) (k : ℤ) (x : space D) : space D := ⟨shift k x.val,shift_mem x.property k⟩

theorem advance_continuous (D : Data) (k : ℤ) : Continuous (advance D k) :=
  (show Continuous (fun x : space D => shift k x.val) from
    continuous_pi fun t => (continuous_apply (t+k) (A:=fun _ : ℤ => ℕ → ℤ × ℤ)).comp
      continuous_subtype_val).subtype_mk (fun x => shift_mem x.property k)

end ZeroSeminorm.Encoding
