module

public import Proofs.BiasDelete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def pairSize (M N : Mat ι) (i j : ι) := ‖M i j‖^2 + ‖M j i‖^2 + ‖N i j‖^2 + ‖N j i‖^2
def pairRate (C : ℝ) :=
  (1+C)*((1+C)*2 + (1+C)^2*(C^2+1)) + (1+C)^3*(C^2+1)
def singleRate (C : ℝ) := (1+C)*(C^2+1)+1
def layerRate (C : ℝ) := singleRate C + pairRate C*(2*C^2+2*(C^2)^2)

theorem layerRate_pos (hc : 0 ≤ C) : 0 ≤ layerRate C := by
  unfold layerRate pairRate singleRate;positivity

theorem pairRate_pos (hc : 0 ≤ C) : 0 ≤ pairRate C := by unfold pairRate;positivity

omit [Fintype ι] [DecidableEq ι] in
theorem products_le (M N : Mat ι) (i j : ι) :
    ‖M i j * M j i‖ ≤ pairSize M N i j ∧
    ‖M i j*N j i+N i j*M j i‖ ≤ 2*pairSize M N i j := by
  unfold pairSize
  constructor
  · rw [norm_mul]
    nlinarith [sq_nonneg (‖M i j‖ - ‖M j i‖),sq_nonneg ‖N i j‖,sq_nonneg ‖N j i‖]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  nlinarith [sq_nonneg (‖M i j‖-‖N j i‖),sq_nonneg (‖N i j‖-‖M j i‖),
    sq_nonneg ‖M i j‖,sq_nonneg ‖M j i‖,sq_nonneg ‖N i j‖,sq_nonneg ‖N j i‖]

theorem pair_sum (M N : Mat ι) (j : ι) (hM : ‖M‖ ≤ C) (hN : ‖N‖ ≤ C^2) :
    ∑ i, pairSize M N i j ≤ 2*C^2+2*(C^2)^2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) hM 2
  have hh' := pow_le_pow_left₀ (norm_nonneg _) hN 2
  simp only [pairSize,sum_add_distrib]
  linarith only [(row M j).trans hh,(col M j).trans hh,(row N j).trans hh',(col N j).trans hh']

namespace Regular
variable (h : Regular P γ p z C)
include h
local notation "T" => core P γ p z

theorem mid_norm (hp : Density p) (b : Bits ι) : ‖middle T p b‖ ≤ C^2 := by
  rw [sq]
  exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (mask_bound hp b)).trans (h.bound b)))
    (h.bound b) (norm_nonneg _) h.pos.le)

theorem mid_abs (hp : Density p) (b : Bits ι) (i : ι) : ‖middle T p b i i - 1‖ ≤ C^2+1 :=
  (norm_sub_le ..).trans (add_le_add ((entry _ _ _).trans (h.mid_norm hp b)) norm_one.le)

theorem charge_bound (hp : Density p) (b : Bits ι) (i : ι) : ‖charge T p b i‖ ≤ singleRate C := by
  refine (norm_add_le ..).trans (add_le_add ?_ norm_one.le)
  rw [norm_mul]
  exact mul_le_mul (h.del_bound b i) (h.mid_abs hp b i) (norm_nonneg _) (by linarith [h.pos])

theorem charge_pair (hp : Density p) {i j : ι} (hi : b i = true) (hj : b j = true) (hne : i ≠ j) :
    ‖charge T p (update b j false) i - charge T p b i‖ ≤
      pairRate C * pairSize (T b) (middle T p b) i j := by
  let d := pairSize (T b) (middle T p b) i j
  have ⟨h0,h1⟩ := products_le (T b) (middle T p b) i j
  have hc := h.pos
  have hd : 0 ≤ d := (norm_nonneg _).trans h0
  have he : ‖deleted T (update b j false) i - deleted T b i‖ ≤ (1+C)^3*d := by
    rw [h.del_change hi hj hne,show ∀ x y u v : ℂ, x*(y*u)*(y*v) = x*y^2*(u*v) from
      fun _ _ _ _ => by ring,norm_mul,norm_mul,norm_pow]
    refine mul_le_mul ?_ h0 (norm_nonneg _) (by positivity)
    rw [show (1+C)^3 = (1+C)*(1+C)^2 by ring]
    exact mul_le_mul (h.del_bound ..) (pow_le_pow_left₀ (norm_nonneg _) (h.del_bound ..) 2)
      (sq_nonneg _) (by positivity)
  have hf : ‖middle T p (update b j false) i i - middle T p b i i‖ ≤
      ((1+C)*2 + (1+C)^2*(C^2+1))*d := by
    rw [h.middle_change i hj,add_mul,mul_assoc (1+C) 2]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (h.del_bound ..) h1 (norm_nonneg _) (by positivity)
    rw [norm_mul,norm_mul,norm_pow]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.del_bound ..) 2)
      (h.mid_abs hp ..) (norm_nonneg _) (by positivity)) h0 (norm_nonneg _) (by positivity)
  have hid : charge T p (update b j false) i - charge T p b i =
      deleted T (update b j false) i * (middle T p (update b j false) i i - middle T p b i i) +
      (deleted T (update b j false) i - deleted T b i) * (middle T p b i i - 1) := by
    unfold charge;ring
  rw [hid]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (h.del_bound ..) hf (norm_nonneg _) (by positivity))
    (mul_le_mul he (h.mid_abs hp ..) (norm_nonneg _) (by positivity))).trans_eq
      (by unfold d pairRate;ring)
end Regular

end Bias

end ManovaMoments
