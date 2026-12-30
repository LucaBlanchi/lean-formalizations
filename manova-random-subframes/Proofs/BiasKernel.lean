module

public import Proofs.BiasTube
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

def mirror (P : Mat ι) := (2:ℂ) • P - 1
def centreInv (P : Mat ι) (γ : ℝ) := mirror P + ((2*γ-1:ℝ):ℂ) • (1:Mat ι)
def kernel (P : Mat ι) (γ p : ℝ) (u : ℂ) (b : Bits ι) :=
  centreInv P γ + ((scale γ:ℂ)*u) • mask p b
def core (P : Mat ι) (γ p : ℝ) (u : ℂ) (b : Bits ι) :=
  ((scale γ:ℂ)*u) • (kernel P γ p u b)⁻¹
def pencil (A : Mat ι) (p : ℝ) (u : ℂ) (b : Bits ι) :=
  1 + u • (A*mask p b)

structure Regular (P : Mat ι) (γ p : ℝ) (u : ℂ) (C : ℝ) : Prop where
  one : 1 ≤ C
  unit : ∀ b, IsUnit (kernel P γ p u b)
  bound : ∀ b, ‖core P γ p u b‖ ≤ C

theorem unit_right {M : Mat ι} (h : IsUnit M) : M*M⁻¹=1 :=
  mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp h)

theorem unit_left {M : Mat ι} (h : IsUnit M) : M⁻¹*M=1 :=
  nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp h)

theorem mirror_sq (h : Projection P) : mirror P * mirror P = 1 := by
  rw [mirror,two_smul,sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,h.idem]
  abel

theorem mirror_norm (h : Projection P) : ‖mirror P‖ ≤ 1 := by
  have hh : ‖(mirror P)ᴴ * mirror P‖ = ‖mirror P‖ * ‖mirror P‖ := CStarRing.norm_star_mul_self
  have hs : (mirror P)ᴴ = mirror P := by simp [mirror,h.star]
  rw [hs,mirror_sq h] at hh
  nlinarith [projected (A:=(1:Mat ι)) (by simp) (by simp)]

omit [Fintype ι] in
theorem reflects (P : Mat ι) (γ p : ℝ) (u : ℂ) (b : Bits ι) :
    kernel P γ p u b = mirror P + diagonal (fun i => tiltBit γ p u (b i)) := by
  rw [kernel,centreInv,add_assoc,mask,←diagonal_smul,←diagonal_one,←diagonal_smul,diagonal_add]
  simp [tiltBit]

theorem mirror_inverse (h : Projection P) {D : Mat ι} (ha : 0 < a) (hd : ‖D‖ ≤ 1-a) :
    IsUnit (mirror P + D) ∧ ‖(mirror P + D)⁻¹‖ ≤ a⁻¹ := by
  have hm := mirror_norm h
  have hh : ‖mirror P * D‖ ≤ 1-a :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans hd)
  have he : mirror P * (mirror P + D) = 1 - -(mirror P * D) := by
    rw [Matrix.mul_add,mirror_sq h,sub_neg_eq_add]
  have hu : IsUnit (mirror P + D) := isUnit_of_mul_isUnit_right (show IsUnit (mirror P * (mirror P+D)) by
    rw [he]; apply isUnit_one_sub_of_norm_lt_one;rw [norm_neg];linarith)
  refine ⟨hu,?_⟩
  let V := (mirror P + D)⁻¹
  have hv : V = mirror P - mirror P * D * V := by
    have hg := congrArg (fun M => M*V) he
    change mirror P * (mirror P + D) * V = (1 - -(mirror P * D))*V at hg
    rw [Matrix.mul_assoc,show (mirror P+D)*V = 1 from unit_right hu,Matrix.mul_one,
      sub_neg_eq_add,Matrix.add_mul,Matrix.one_mul] at hg
    exact eq_sub_iff_add_eq.mpr hg.symm
  have hi := norm_sub_le (mirror P) (mirror P * D * V)
  rw [←hv] at hi
  rw [←one_div a,le_div_iff₀ ha]
  change ‖V‖*a ≤ 1
  linarith only [hi,hm,(norm_mul_le (mirror P*D) V).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))]

def ceiling (a : ℝ) := 1 + (a⁻¹*2)*(a^2)⁻¹

theorem Box.regular (h : Box a γ p t) (hf : Flat γ P) (hs : s ∈ Set.Icc 0 p) (hz : z ∈ tube a) :
    Regular P γ s (track p t s*z) (ceiling a) := by
  have ha := h.positive
  have hinv (b : Bits ι) : IsUnit (kernel P γ s (track p t s*z) b) ∧
      ‖(kernel P γ s (track p t s*z) b)⁻¹‖ ≤ (a^2)⁻¹ := by
    rw [reflects]
    apply mirror_inverse (P:=P) ⟨hf.1,hf.2.1⟩ (by positivity)
    rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by nlinarith [h.le])]
    exact fun i => h.tilt_bound hs hz (b i)
  refine ⟨le_add_of_nonneg_right (by positivity),fun b => (hinv b).1,fun b => ?_⟩
  have ⟨hs1,hs2⟩ := scale_bounds ⟨h.g.le,h.gc.le⟩
  have ⟨ht,ht',_⟩ := h.range hs
  rw [core,norm_smul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs1,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  refine mul_le_mul ?_ (hinv b).2 (norm_nonneg _) (by positivity)
  exact (mul_le_of_le_one_left (by positivity) hs2).trans
    (mul_le_mul (ht'.trans h.tle) (tube_norm h.positive h.le hz).2 (norm_nonneg _) (by positivity))

end Bias

end ManovaMoments
