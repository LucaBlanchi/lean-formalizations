module

public import Proofs.ShiftCompletion

@[expose] public section

namespace ZeroSeminorm.Encoding

open Finset
variable {D : Data} {x z : Point} {n : ℕ}

theorem complete_valid (h : test D n z) (t : ℤ) (j : ℕ) :
    valid D (complete D n z) t j := by
  refine ⟨pad_bound h _ _,?_,complete_diff h t j⟩
  have H := mem_Icc.mp (clip_mem n t)
  by_cases hj : j < n
  · simp only [height,complete,ite_eq_left hj]
    by_cases ht : clip n t < n
    · exact (h.1 _ (mem_Ico.mpr ⟨H.1,ht⟩) _ (mem_range.mpr hj)).2.1
    rw [show clip n t = n by omega]
    exact h.2.1 _ (mem_range.mpr hj)
  · simp only [height,complete,ite_eq_right hj]
    exact margin_bound _ h (by omega) le_rfl H.2

theorem complete_bound (h : test D n z) (j : ℕ) (a b : ℤ) (hab : a ≤ b) :
    bound D (complete D n z) j a b := by
  change _ * |∑ t ∈ Ico a b, dot D.u j (pad n z t)| ≤ _
  have ha := clip_mem n a
  have hb := clip_mem n b
  by_cases hj : j < n
  · rw [inside_dot D.u hj hab]
    have h₀ : clip n a ≤ clip n b := by unfold clip;omega
    have H := h.2.2 _ (mem_range.mpr hj) _ ha _ (mem_Icc.mpr ⟨h₀,(mem_Icc.mp hb).2⟩)
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_left
      (show clip n b - clip n a ≤ b-a by unfold clip;omega) (by positivity)) le_rfl)
  · rw [clip_dot D.u j hab]
    exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sub_nonneg.mpr hab))
      (mul_le_mul_of_nonneg_left
        (margin_bound _ h (by omega) (mem_Icc.mp ha).1 (mem_Icc.mp hb).2) (by positivity))

theorem complete_mem (h : test D n z) : complete D n z ∈ space D :=
  ⟨complete_valid h,complete_bound h⟩

theorem dot_captured (h : capture n x z) {t : ℤ} {j : ℕ} (ht : t ∈ Ico (0:ℤ) n)
    (hj : j ∈ range n) (v : Rows) : dot v j (primary x t) = dot v j (primary z t) := by
  apply sum_congr rfl
  intro i hi
  rw [h.1 _ ht i (by simp only [mem_range] at *;omega)]

theorem test_of_capture (hx : x ∈ space D) (h : capture n x z) : test D n z := by
  refine ⟨?_,?_,?_⟩
  · intro t ht j hj
    have ht' := mem_Ico.mp ht
    have H := hx.1 t j
    rw [valid,h.1 _ ht j hj,h.2 t (by rw [mem_Icc];omega) j hj,
      h.2 (t+1) (by rw [mem_Icc];omega) j hj,dot_captured h ht hj] at H
    exact H
  · intro j hj
    rw [← h.2 n (by simp) j hj]
    exact (hx.1 _ _).2.1
  · intro j hj a ha b hb
    have he : ∑ t ∈ Ico a b, dot D.u j (primary x t) = ∑ t ∈ Ico a b, dot D.u j (primary z t) := by
      apply sum_congr rfl
      intro t ht
      exact dot_captured h (by simp only [mem_Icc,mem_Ico] at *;omega) hj _
    rw [bound,← he]
    exact hx.2 _ _ _ (mem_Icc.mp hb).1

/-- Boolean recognition on any window, with the extra endpoint for the height functions. -/
theorem occurrence (D : Data) (n : ℕ) (z : Point) :
    accepts D n z = true ↔ ∃ x ∈ space D, capture n x z := by
  let _ := decision D n z
  unfold accepts
  rw [decide_eq_true_iff]
  exact ⟨fun hz => ⟨_,complete_mem hz,capture_complete _ _ _⟩,
    fun ⟨_,hx,hx'⟩ => test_of_capture hx hx'⟩

end ZeroSeminorm.Encoding
