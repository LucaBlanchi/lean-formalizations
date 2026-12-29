module

public import Proofs.ShiftSpec
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ZeroSeminorm.Encoding

open Finset

variable {D : Data} {n i j : ℕ} {z : Point} {t a b : ℤ}

theorem margin_nonneg (D : Data) (v : Rows) (j : ℕ) : 0 ≤ margin D v j :=
  sum_nonneg (fun _ _ => by positivity)

def clip (n : ℕ) (t : ℤ) := max 0 (min (n:ℤ) t)

theorem clip_mem (n : ℕ) (t : ℤ) : clip n t ∈ Icc (0:ℤ) n := by
  rw [mem_Icc];unfold clip;omega

def pad (n : ℕ) (z : Point) (t : ℤ) (i : ℕ) :=
  if i < n ∧ 0 ≤ t ∧ t < n then primary z t i else 0

def complete (D : Data) (n : ℕ) (z : Point) : Point := fun t j =>
  (pad n z t j,if j < n then height z (clip n t) j
    else ∑ k ∈ Ico 0 (clip n t), dot D.r j (pad n z k))

theorem capture_complete (D : Data) (n : ℕ) (z : Point) : capture n (complete D n z) z := by
  constructor
  · intro t ht i hi
    change pad n z t i = _
    rw [pad,ite_eq_left ⟨mem_range.mp hi,mem_Ico.mp ht⟩]
  · intro t ht i hi
    have H := mem_Icc.mp ht
    have he : clip n t = t := by unfold clip;omega
    simp [height,complete,mem_range.mp hi,he]

theorem pad_bound (h : test D n z) (t i) : |pad n z t i| ≤ D.R i := by
  rw [pad]
  split
  · next hv => exact (h.1 _ (mem_Ico.mpr hv.2) _ (mem_range.mpr hv.1)).1
  · simp

theorem pad_dot (v : Rows) (hj : j < n) (ht : t ∈ Ico (0:ℤ) n) :
    dot v j (pad n z t) = dot v j (primary z t) := by
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [pad,ite_eq_left ⟨by omega,mem_Ico.mp ht⟩]

theorem pad_dot_zero (v : Rows) (j : ℕ) (ht : t ∉ Ico (0:ℤ) n) :
    dot v j (pad n z t) = 0 := by
  simp only [mem_Ico] at ht
  simp [dot,pad,ht]

theorem clip_dot (v : Rows) (j : ℕ) (hab : a ≤ b) :
    ∑ t ∈ Ico a b, dot v j (pad n z t) = ∑ t ∈ Ico (clip n a) (clip n b), dot v j (pad n z t) := by
  symm
  apply sum_subset
  · intro x hx
    simp only [clip,mem_Ico] at *
    omega
  · intro t ht h'
    apply pad_dot_zero
    simp only [clip,mem_Ico] at *
    omega

theorem inside_dot (v : Rows) (hj : j < n) (hab : a ≤ b) :
    ∑ t ∈ Ico a b, dot v j (pad n z t) = ∑ t ∈ Ico (clip n a) (clip n b), dot v j (primary z t) := by
  rw [clip_dot v j hab]
  apply sum_congr rfl
  intro t ht
  apply pad_dot v hj
  simp only [clip,mem_Ico] at *
  omega

theorem margin_bound (v : Rows) (h : test D n z) (hj : n ≤ j)
    (ha : 0 ≤ a) (hb : b ≤ n) :
    |∑ t ∈ Ico a b, dot v j (pad n z t)| ≤ margin D v j := by
  unfold dot
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sum,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun t _ => pad_bound h t i)).trans
  rw [sum_const,nsmul_eq_mul,Int.card_Ico]
  exact le_add_of_nonneg_of_le zero_le_one
    (mul_le_mul_of_nonneg_right (by omega) (by positivity))

theorem complete_diff (h : test D n z) (t : ℤ) (j : ℕ) :
    height (complete D n z) (t+1) j - height (complete D n z) t j =
      dot D.r j (pad n z t) := by
  by_cases ht : t ∈ Ico (0:ℤ) n
  · have H := mem_Ico.mp ht
    have ht₀ : clip n t = t := by unfold clip; omega
    have ht₁ : clip n (t+1) = t+1 := by unfold clip; omega
    by_cases hj : j < n
    · simp only [height,complete,ite_eq_left hj,ht₀,ht₁,pad_dot D.r hj ht]
      exact (h.1 t ht j (mem_range.mpr hj)).2.2
    · simp only [height,complete,ite_eq_right hj,ht₀,ht₁]
      have he : Ico 0 (t+1) = insert t (Ico 0 t) := by
        ext;simp only [mem_insert,mem_Ico];omega
      rw [he,sum_insert (by simp),add_sub_cancel_right]
  · have he : clip n (t+1) = clip n t := by
      rw [mem_Ico] at ht; unfold clip; omega
    simp only [height,complete,he,sub_self,pad_dot_zero D.r j ht]

end ZeroSeminorm.Encoding
