module

public import Proofs.Numerals
public import Proofs.BiasSpectrum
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

variable {m : Option ℕ} {Q : Mat ι} {u : ℂ}

attribute [local instance] twoAtLeastTwo in
def logBias (m : Option ℕ) (Q : Mat ι) (x : ℝ) :=
  x^3/(2*(1-x)) - Real.log ((1-(x:ℂ) • square Q).det).re / 2 -
    fixedTerm m * x/(2*(1-x))

def regularPart (m : Option ℕ) (u : ℂ) :=
  (1-(fixedTerm m:ℂ))*(u/(1-u)^2)-u-2*u^2

def envelope (a : ℝ) := 1/(a/2)^2 + 3 + 1/(a/2)

theorem denom (hu : ‖u‖ ≤ 1-a) : a ≤ ‖1-u‖ := by
  have hh := norm_le_norm_sub_add (1:ℂ) u
  rw [norm_one] at hh
  linarith

theorem denom_ne (hu : ‖u‖ < 1) : 1-u ≠ 0 :=
  sub_ne_zero.mpr (by rintro rfl;simp at hu)

theorem regular_norm (m : Option ℕ) (ha : 0 < a) (hu : ‖u‖ ≤ 1-a) :
    ‖regularPart m u‖ ≤ 1/a^2 + 3 := by
  have hh : ‖u‖ ≤ 1 := by linarith
  have he : ‖1-(fixedTerm m:ℂ)‖ ≤ 1 := by cases m <;> simp [fixedTerm]
  have ht := pow_le_pow_left₀ ha.le (denom hu) 2
  unfold regularPart
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_ofNat]
  have h1 := mul_le_of_le_one_left (show 0 ≤ ‖u‖/‖1-u‖^2 by positivity) he
  have h2 := div_le_div₀ zero_le_one hh (sq_pos_of_pos ha) ht
  linarith only [h1,h2,hh,pow_le_pow_left₀ (norm_nonneg _) hh 2]

namespace Phases
variable (h : Phases Q)

def phasePart (u : ℂ) := ∑ i, ((1-u*(h.roots i:ℂ))⁻¹-1)
def model (m : Option ℕ) (x : ℝ) (z : ℂ) := regularPart m (z^2*x) + h.phasePart (z^2*x)

theorem model_zero (m : Option ℕ) (x : ℝ) : h.model m x 0 = 0 := by
  simp [model,regularPart,phasePart]

variable [Nonempty ι]

theorem root_mul (u : ℂ) (i : ι) : ‖u*(h.roots i:ℂ)‖ ≤ ‖u‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (h.root_abs i)

theorem phase_norm (ha : 0 < a) (hu : ‖u‖ ≤ 1-a) : ‖h.phasePart u‖ ≤ 1/a := by
  have hh : ‖u‖ < 1 := by linarith
  have he (i : ι) : (1-u*(h.roots i:ℂ))⁻¹-1 =
      (u*h.roots i)^2/(1-u*h.roots i) + u*h.roots i := by
    have := denom_ne ((h.root_mul u i).trans_lt hh)
    field_simp;ring
  have hz : (∑ i, (h.roots i:ℂ)) = 0 := by rw [←Complex.ofReal_sum,h.roots_zero,Complex.ofReal_zero]
  simp only [phasePart,he,sum_add_distrib,←Finset.mul_sum,hz,mul_zero,add_zero]
  refine (norm_sum_le ..).trans (le_trans ?_ (div_le_div_of_nonneg_right h.roots_sq ha.le))
  rw [Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact div_le_div₀ (sq_nonneg _) (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hh.le))
    ha (denom ((h.root_mul u i).trans hu))

theorem model_norm (m : Option ℕ) (h0 : Box a γ p t) (hz : z ∈ tube a) :
    ‖h.model m (weight γ p t) z‖ ≤ envelope a := by
  have hu := h0.weight_complex hz
  exact (norm_add_le ..).trans (add_le_add (regular_norm m (half_pos h0.positive) hu)
    (h.phase_norm (half_pos h0.positive) hu))

theorem model_diff (m : Option ℕ) (h0 : Box a γ p t) (hz : z ∈ tube a) :
    DifferentiableAt ℂ (h.model m (weight γ p t)) z := by
  have hu := (h0.weight_complex hz).trans_lt (sub_lt_self _ (half_pos h0.positive))
  have hd := denom_ne hu
  have he (i : ι) := denom_ne ((h.root_mul _ i).trans_lt hu)
  unfold model phasePart regularPart
  fun_prop (disch := first | assumption | apply he | positivity)

end Phases

end Bias

end ManovaMoments
