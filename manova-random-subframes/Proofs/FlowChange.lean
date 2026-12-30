module

public import Proofs.BiasDynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

def M (P : Mat ι) (γ s : ℝ) (z : ℂ) (b : Bits ι) :=
  (scale γ:ℂ) • (kernel P γ s z b)⁻¹

structure Good (P : Mat ι) (γ s : ℝ) (z : ℂ) (C : ℝ) : Prop where
  one : 1 ≤ C
  small : ‖z‖ ≤ C
  unit : ∀ b, IsUnit (kernel P γ s z b)
  bound : ∀ b, ‖M P γ s z b‖ ≤ C

def change (z : ℂ) (T : Bits ι → Mat ι) (b : Bits ι) (k : ι) (d : Bool) :=
  -(z*sign b k d) * (1-z*sign b k d*T (update b k d) k k)

namespace Good
variable (h : Good P γ s z C)
include h

theorem ent (b : Bits ι) (i j : ι) : ‖M P γ s z b i j‖ ≤ C :=
  (entry _ _ _).trans (h.bound b)

theorem pos : 0 < C := zero_lt_one.trans_le h.one

theorem change_left (b : Bits ι) (k i j : ι) (d : Bool) :
    M P γ s z (update b k d) i j - M P γ s z b i j =
      -(z*sign b k d) * M P γ s z (update b k d) i k * M P γ s z b k j := by
  rw [←Matrix.sub_apply,M,M,←smul_sub,inverse_sub (h.unit _) (h.unit _),
    kernel_change,Matrix.mul_smul,Matrix.smul_mul,smul_neg,smul_smul,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul,kick_mul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem change_right (b : Bits ι) (k i j : ι) (d : Bool) :
    M P γ s z (update b k d) i j - M P γ s z b i j =
      -(z*sign b k d) * M P γ s z b i k * M P γ s z (update b k d) k j := by
  rw [←Matrix.sub_apply,←neg_sub,M,M,←smul_sub,inverse_sub (h.unit _) (h.unit _),
    ←neg_sub (kernel P γ s z (update b k d)),kernel_change,Matrix.mul_neg,Matrix.neg_mul,
    neg_neg,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul,kick_mul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem replacement (b : Bits ι) (k i j : ι) (d : Bool) :
    M P γ s z (update b k d) i j - M P γ s z b i j =
      change z (M P γ s z) b k d * M P γ s z b i k * M P γ s z b k j := by
  rw [h.change_left,change]
  linear_combination -(z*sign b k d) * M P γ s z b k j * h.change_right b k i k d

theorem jump_size (b : Bits ι) (k i j : ι) :
    ‖delta (M P γ s z) b k i j‖ ≤
      ‖z‖*(1+C*C)*‖M P γ s z b i k‖*‖M P γ s z b k j‖ := by
  rw [delta,Matrix.sub_apply,h.replacement,norm_mul,norm_mul,change,norm_mul,norm_neg]
  gcongr
  · exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (sign_small ..))
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,norm_mul,norm_mul]
  exact add_le_add le_rfl (mul_le_mul
    ((mul_le_of_le_one_right (norm_nonneg _) (sign_small ..)).trans h.small) (h.ent ..)
    (norm_nonneg _) h.pos.le)

theorem diag_size (b : Bits ι) (k : ι) (d : Bool) :
    ‖M P γ s z (update b k d) k k‖ ≤ (1+C*C)*‖M P γ s z b k k‖ := by
  have hh := norm_le_norm_sub_add (M P γ s z (update b k d) k k) (M P γ s z b k k)
  rw [h.change_left,norm_mul,norm_mul,norm_neg,norm_mul] at hh
  have hg := mul_le_mul
    ((mul_le_of_le_one_right (norm_nonneg _) (sign_small b k d)).trans h.small)
    (h.ent (update b k d) k k) (norm_nonneg _) h.pos.le
  linarith only [hh,mul_le_mul_of_nonneg_right hg (norm_nonneg (M P γ s z b k k))]

end Good


end Flow

end ManovaMoments
