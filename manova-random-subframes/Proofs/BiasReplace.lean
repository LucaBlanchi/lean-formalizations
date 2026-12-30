module

public import Proofs.BiasPencil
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

def sign (b : Bits ι) (k : ι) (d : Bool) : ℂ := bit 0 d - bit 0 (b k)
def kick (k : ι) : Mat ι := diagonal fun i => if i=k then 1 else 0
def factor (T : Bits ι → Mat ι) (b : Bits ι) (k : ι) (d : Bool) :=
  -(sign b k d) * (1-sign b k d*T (update b k d) k k)

omit [Fintype ι] [DecidableEq ι] in
theorem sign_small (b : Bits ι) (k : ι) (d : Bool) :
    ‖sign b k d‖ ≤ 1 := by cases h : b k <;> cases d <;> simp [h,sign,bit]

theorem kick_mul (M N : Mat ι) (k i j : ι) :
    (M*kick k*N) i j = M i k*N k j := by rw [Matrix.mul_apply];simp [kick,mul_diagonal]

omit [Fintype ι] in
theorem mask_change (p : ℝ) (b : Bits ι) (k : ι) (d : Bool) :
    mask p (update b k d) = mask p b + sign b k d • kick k := by
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases h : i=k
    · subst k
      cases hb : b i <;> cases d <;> simp [mask,sign,kick,bit,hb] <;> ring
    simp [mask,kick,h,update_of_ne]
  simp [mask,kick,hij]

omit [Fintype ι] in
theorem kernel_change (P : Mat ι) (γ p : ℝ) (z : ℂ) (b : Bits ι) (k : ι) (d : Bool) :
    kernel P γ p z (update b k d) - kernel P γ p z b =
      ((scale γ:ℂ)*z*sign b k d) • kick k := by
  rw [kernel,kernel,mask_change,smul_add,smul_smul,←add_assoc,add_sub_cancel_left]

theorem inverse_sub {M N : Mat ι} (h : IsUnit M) (g : IsUnit N) :
    M⁻¹-N⁻¹ = -(M⁻¹*(M-N)*N⁻¹) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,unit_left h,Matrix.one_mul,Matrix.mul_assoc,unit_right g,
    Matrix.mul_one,neg_sub]

namespace Regular
variable (h : Regular P γ p z C)
include h

theorem pos : 0 < C := zero_lt_one.trans_le h.one

theorem ent (b : Bits ι) (i j : ι) : ‖core P γ p z b i j‖ ≤ C :=
  (entry _ _ _).trans (h.bound b)

theorem change_left (b : Bits ι) (k i j : ι) (d : Bool) :
    core P γ p z (update b k d) i j - core P γ p z b i j =
      -sign b k d * core P γ p z (update b k d) i k * core P γ p z b k j := by
  rw [←Matrix.sub_apply,core,core,←smul_sub,inverse_sub (h.unit _) (h.unit _),
    kernel_change,Matrix.mul_smul,Matrix.smul_mul,smul_neg,smul_smul,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul,kick_mul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem change_right (b : Bits ι) (k i j : ι) (d : Bool) :
    core P γ p z (update b k d) i j - core P γ p z b i j =
      -sign b k d * core P γ p z b i k * core P γ p z (update b k d) k j := by
  rw [←Matrix.sub_apply,←neg_sub,core,core,←smul_sub,inverse_sub (h.unit _) (h.unit _),
    ←neg_sub (kernel P γ p z (update b k d)),kernel_change,Matrix.mul_neg,Matrix.neg_mul,
    neg_neg,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul,kick_mul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem replacement (b : Bits ι) (k i j : ι) (d : Bool) :
    core P γ p z (update b k d) i j - core P γ p z b i j =
      factor (core P γ p z) b k d * core P γ p z b i k * core P γ p z b k j := by
  rw [h.change_left,factor]
  linear_combination -sign b k d * core P γ p z b k j * h.change_right b k i k d

theorem factor_norm (b : Bits ι) (k : ι) (d : Bool) :
    ‖factor (core P γ p z) b k d‖ ≤ 1+C := by
  rw [factor,norm_mul,norm_neg]
  refine (mul_le_of_le_one_left (norm_nonneg _) (sign_small ..)).trans ((norm_sub_le ..).trans ?_)
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (sign_small ..)).trans (h.ent ..))

theorem replace_matrix (b : Bits ι) (k : ι) (d : Bool) :
    core P γ p z (update b k d) = core P γ p z b + factor (core P γ p z) b k d •
      (core P γ p z b*kick k*core P γ p z b) := by
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,kick_mul,←mul_assoc,
    ←h.replacement,add_sub_cancel]

end Regular

end Bias

end ManovaMoments
