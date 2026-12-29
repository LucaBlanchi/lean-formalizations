module

public import Proofs.Matrix
public import Proofs.Fourth
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ} {A : Mat ι} {z : ℂ}

def K (A : Mat ι) (p : ℝ) (z : ℂ) (b : Bits ι) := resolvent A (mask p b) z

def item (A : Mat ι) (p : ℝ) (z : ℂ) (i j : ι) (b : Bits ι) := K A p z b i j

structure Small (A : Mat ι) (p : ℝ) (z : ℂ) : Prop where
  density : Density p
  contraction : ‖A‖ ≤ 1
  centered : ∀ i, A i i = 0
  radius : ‖z‖ ≤ 1/100

namespace Small

variable (h : Small A p z)
include h

theorem half : ‖z‖ ≤ 1/2 := by linarith [h.radius]

theorem bound (b : Bits ι) : ‖K A p z b‖ ≤ 2 :=
  resolvent_bound h.contraction (mask_bound h.density b) h.half

theorem bound_entry (b : Bits ι) (i j : ι) : ‖K A p z b i j‖ ≤ 2 :=
  (entry _ _ _).trans (h.bound b)

theorem jump_eq (b : Bits ι) (i j k : ι) :
    jump k (item A p z i j) b =
      z * (K A p z (update b k true) i k * K A p z (update b k false) k j) := by
  let X := mask p (update b k true)
  let Y := mask p (update b k false)
  have he : X - Y = diagonal (fun l => if l=k then 1 else 0) := by
    ext a b'
    by_cases ha : a=k
    · subst a
      by_cases hb : b'=k
      · subst b';simp [X,Y,mask,bit]
      · simp [X,Y,mask,Ne.symm hb]
    · by_cases hb : a=b'
      · subst b';simp [X,Y,mask,ha]
      · simp [X,Y,mask,hb]
  change (resolvent A X z - resolvent A Y z) i j = _
  rw [resolvent_delta h.contraction (mask_bound h.density _) (mask_bound h.density _) h.half,he,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  simp [mul_diagonal,K]

theorem jump_bound (b : Bits ι) (i j k : ι) :
    ‖jump k (item A p z i j) b‖ ≤ 1/50 * ‖K A p z b i k‖ * ‖K A p z b k j‖ := by
  let X := K A p z (update b k true)
  let Y := K A p z (update b k false)
  have he (u v) : ‖X u v - Y u v‖ = ‖z‖ * (‖X u k‖ * ‖Y k v‖) := by
    change ‖jump k (item A p z u v) b‖ = _
    rw [h.jump_eq,norm_mul,norm_mul]
  change ‖X i j - Y i j‖ ≤ _
  rw [he]
  have hb := update_eq_self k b
  cases h' : b k <;> rw [h'] at hb
  · rw [←show Y = K A p z b by unfold Y; rw [hb]]
    have hX : ‖X i k‖ ≤ 2*‖Y i k‖ := by
      have hh := norm_le_norm_sub_add (X i k) (Y i k)
      rw [he] at hh
      have hY : ‖Y k k‖ ≤ 2 := h.bound_entry _ _ _
      linarith [norm_nonneg (X i k),mul_le_mul_of_nonneg_right
        (mul_le_mul h.radius hY (norm_nonneg _) (by norm_num)) (norm_nonneg (X i k))]
    calc
      _ ≤ 1/100 * (2*‖Y i k‖ * ‖Y k j‖) := mul_le_mul h.radius
        (mul_le_mul_of_nonneg_right hX (norm_nonneg _)) (by positivity) (by norm_num)
      _ = _ := by ring
  · rw [←show X = K A p z b by unfold X;rw [hb]]
    have hY : ‖Y k j‖ ≤ 2*‖X k j‖ := by
      have hh := norm_le_norm_sub_add (Y k j) (X k j)
      rw [norm_sub_rev,he] at hh
      have hX : ‖X k k‖ ≤ 2 := h.bound_entry _ _ _
      linarith [norm_nonneg (Y k j),mul_le_mul_of_nonneg_right
        (mul_le_mul h.radius hX (norm_nonneg _) (by norm_num)) (norm_nonneg (Y k j))]
    calc
      _ ≤ 1/100 * (‖X i k‖ * (2*‖X k j‖)) := mul_le_mul h.radius
        (mul_le_mul_of_nonneg_left hY (norm_nonneg _)) (by positivity) (by norm_num)
      _ = _ := by ring

end Small
end ManovaMoments
