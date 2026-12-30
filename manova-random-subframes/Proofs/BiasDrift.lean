module

public import Proofs.BiasExtra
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

def ghost (T : Bits ι → Mat ι) (b : Bits ι) (i : ι) :=
  if b i then 0 else T (update b i true) i i
def drift (T : Bits ι → Mat ι) (b : Bits ι) := T b*(diagonal (ghost T b)*T b)
def speed (M : Mat ι) (s : ℝ) (b : Bits ι) :=
  (((1-s)⁻¹:ℝ):ℂ) • (M + M*(1-mask 0 b)*M)
def delta (T : Bits ι → Mat ι) (b : Bits ι) (k : ι) := T (update b k true) - T b
def driftFactor (C : ℝ) := C^2*((1+C)^2*C^2)
def growth (C : ℝ) := 4+2*C^2+3*driftFactor C+tax C

theorem growth_pos (C : ℝ) : 0 ≤ growth C := by
  unfold growth driftFactor tax edgeTax;positivity

namespace Regular
variable (h : Regular P γ s z C)
include h

theorem ghost_bound (b : Bits ι) (i : ι) :
    ‖ghost (core P γ s z) b i‖ ≤ (1+C)*‖core P γ s z b i i‖ := by
  have hc := h.pos
  unfold ghost
  split
  · rw [norm_zero];positivity
  rename_i h0
  have hi := h.change_left b i i i true
  rw [show sign b i true = 1 by simp [sign,bit,h0]] at hi
  have hh := norm_le_norm_sub_add (core P γ s z (update b i true) i i) (core P γ s z b i i)
  rw [hi,norm_mul,norm_mul,norm_neg,norm_one,one_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (h.ent (update b i true) i i)
    (norm_nonneg (core P γ s z b i i))]

theorem drift_bound (b : Bits ι) :
    fro (drift (core P γ s z) b) ≤ driftFactor C*cost (core P γ s z b) := by
  let T := core P γ s z
  let M := T b
  have hh := pow_le_pow_left₀ (norm_nonneg M) (h.bound b) 2
  have hg : fro (diagonal (ghost T b)*M) ≤ (1+C)^2*C^2*diagEnergy M := by
    rw [diagEnergy,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [diagonal_mul,norm_mul,mul_pow,←Finset.mul_sum]
    apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h.ghost_bound b i) 2)
      ((row M i).trans hh) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq
    unfold M T;ring
  refine (fro_mul M _).trans ?_
  have hh' : 0 ≤ fro (diagonal (ghost T b)*M) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul hh hg hh' (sq_nonneg _)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (energy_nonneg _)) (by positivity)

theorem cancellation (hs : s < 1) (b : Bits ι) :
    ((1-s:ℝ):ℂ) • speed (core P γ s z b) s b + ∑ k, delta (core P γ s z) b k =
      core P γ s z b + drift (core P γ s z) b := by
  rw [speed,smul_smul,←Complex.ofReal_mul,mul_inv_cancel₀ (sub_pos.mpr hs).ne',
    Complex.ofReal_one,one_smul,add_assoc]
  congr 1
  have he : 1-mask 0 b = diagonal (fun k => sign b k true) := by
    ext i j
    by_cases h : i=j <;> simp [h,mask,sign,bit,one_apply]
  rw [he,drift,←Matrix.mul_assoc]
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,←sum_add_distrib,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal,mul_diagonal,delta,Matrix.sub_apply,h.replacement]
  unfold factor ghost sign
  cases b k <;> simp [bit];ring

theorem generator (hs : s < 1) (b : Bits ι) :
    (1-s)*diffCost (core P γ s z b) (speed (core P γ s z b) s b) +
    updates (fun c => cost (core P γ s z c)) b ≤ growth C * cost (core P γ s z b) := by
  let T := core P γ s z
  let V := delta T b
  let M := T b
  have hu : updates (fun c => cost (T c)) b ≤ ∑ k, (diffCost M (V k) + extra M (V k)) := by
    refine sum_le_sum fun k _ => ?_
    simpa only [M,V,delta,add_sub_cancel] using cost_remainder M (V k)
  rw [sum_add_distrib] at hu
  have hv (k i j : ι) : ‖V k i j‖ ≤ (1+C)*‖M i k‖*‖M k j‖ := by
    unfold V delta T
    rw [Matrix.sub_apply,h.replacement,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.factor_norm ..) (norm_nonneg _)) (norm_nonneg _)
  apply (add_le_add le_rfl hu).trans
  rw [←add_assoc,diff_sum]
  change diffCost M (_ + ∑ k, delta (core P γ s z) b k) + _ ≤ _
  rw [h.cancellation hs]
  apply (add_le_add (diff_bound M _ (h.bound b)) (extra_total (h.bound b) V hv)).trans
  unfold growth
  change _ ≤ _ * cost M
  linarith only [show fro (drift T b) ≤ driftFactor C * cost M from h.drift_bound b]
end Regular

end Bias

end ManovaMoments
