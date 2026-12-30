module

public import Proofs.ConvexLawCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

def LipschitzBits (K : ℝ) (X : Bits ι → ℝ) :=
  ∀ b i, |X (update b i true) - X (update b i false)| ≤ K

def averageOut (p : ℝ) (i : ι) (X : Bits ι → ℝ) (b : Bits ι) :=
  p*X (update b i true) + (1-p)*X (update b i false)

theorem weighted (hp : Density p) {x y : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) :
    |p*x+(1-p)*y| ≤ K := by
  have hq := sub_nonneg.mpr hp.2
  exact (abs_add_le ..).trans (by
    rw [abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg hq]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hp.1) (mul_le_mul_of_nonneg_left hy hq)).trans_eq
      (by ring))

omit [Fintype ι] in
theorem average_lipschitz (hp : Density p) (hX : LipschitzBits K X) (i : ι) :
    LipschitzBits K (averageOut p i X) := by
  intro b j
  by_cases h : i=j
  · subst j
    simp [averageOut]
    exact (abs_nonneg _).trans (hX b i)
  unfold averageOut
  rw [update_comm (Ne.symm h),update_comm (Ne.symm h),update_comm (Ne.symm h),update_comm (Ne.symm h)]
  convert weighted hp (hX (update b i true) j) (hX (update b i false) j) using 2
  ring

theorem exp_scalar (hp : Density p) {x y : ℝ} (hd : |x-y| ≤ K)
    (ht : |t| * K ≤ 1) :
    p*exp (t*x)+(1-p)*exp (t*y) ≤ exp ((t*K)^2) * exp (t*(p*x+(1-p)*y)) := by
  let z := p*x+(1-p)*y
  have hx : |x-z| ≤ K := by
    rw [show x-z = (1-p)*(x-y) by unfold z;ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hp.1])).trans hd
  have hy : |y-z| ≤ K := by
    rw [show y-z = p*(y-x) by unfold z;ring,abs_mul,abs_of_nonneg hp.1,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans hd
  have he (v : ℝ) (hv : |v-z| ≤ K) :
      exp (t*v) ≤ (1+t*(v-z)+(t*K)^2)*exp (t*z) := by
    have hh := mul_le_mul_of_nonneg_left hv (abs_nonneg t)
    rw [←abs_mul] at hh
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow |t|,sq_abs,←mul_pow] at hs
    rw [show t*v=t*(v-z)+t*z by ring,exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith [abs_le.mp (abs_exp_sub_one_sub_id_le (hh.trans ht))]
  have hh := add_le_add (mul_le_mul_of_nonneg_left (he x hx) hp.1)
    (mul_le_mul_of_nonneg_left (he y hy) (sub_nonneg.mpr hp.2))
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp ((t*K)^2)) (exp_pos _).le))
  unfold z
  exact le_of_eq (by ring)

end Sampling

end ManovaMoments
