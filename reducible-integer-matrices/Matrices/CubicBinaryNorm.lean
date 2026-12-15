module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Matrices.BinaryNorm

def norm (a : ℤ) (u : ℤ × ℤ) := u.1^2 + a*u.2^2
def det (u v : ℤ × ℤ) := u.1*v.2 - v.1*u.2
def dot (a : ℤ) (u v : ℤ × ℤ) := u.1*v.1 + a*u.2*v.2
def aux (u v : ℤ × ℤ) := u.1*v.2 + v.1*u.2

variable {a N : ℤ} {u v w : ℤ × ℤ}

theorem norm_identity (a : ℤ) (u v : ℤ × ℤ) :
    dot a u v ^ 2 + a * det u v ^ 2 = norm a u * norm a v := by
  unfold dot det norm
  ring

theorem det_aux_dvd (hv : norm a v = N) (hu : norm a u = N) :
    N ∣ det u v * aux u v := by
  refine ⟨v.2^2-u.2^2,?_⟩
  unfold norm at hv hu
  unfold det aux
  linear_combination v.2^2 * hu - u.2^2 * hv

theorem det_gcd_dvd (hv : norm a v = N) (hu : norm a u = N) :
    N ∣ (Int.gcd N (det u v) : ℤ) * aux u v := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm (det u v)]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_left (det_aux_dvd hv hu) _)

theorem det_cross_dvd (hv : norm a v = N) (hu : norm a u = N)
    (he : Int.gcd N (det w v) = Int.gcd N (det u v)) : N ∣ det w v * aux u v := by
  obtain ⟨k,hk⟩ := Int.gcd_dvd_right N (det w v)
  rw [hk,he,mul_right_comm]
  exact dvd_mul_of_dvd_left (det_gcd_dvd hv hu) _

/-- A common gcd class bounds the area denominator, without a prime-power
root count or unique factorization in a quadratic order. -/
theorem det_dvd (hv : norm a v = N) (hp : IsCoprime v.1 v.2)
    (hu : norm a u = N) (hw : norm a w = N)
    (he : Int.gcd N (det u v) = Int.gcd N (det w v)) :
    N ∣ 2*a*det u w := by
  have hc : IsCoprime N v.2 := by
    rw [← hv,norm,sq,sq,← mul_assoc]
    exact (hp.mul_left hp).add_mul_right_left _
  have hh : N ∣ 2*v.1*v.2*det u w := by
    have h := dvd_sub (det_cross_dvd hv hw he) (det_cross_dvd hv hu he.symm)
    convert h using 1
    unfold det aux
    ring
  apply hc.dvd_of_dvd_mul_right
  apply hc.dvd_of_dvd_mul_right
  apply hc.dvd_of_dvd_mul_right
  have hh' := dvd_sub (dvd_mul_right N (2*v.2*det u w)) (dvd_mul_of_dvd_right hh v.1)
  convert hh' using 1
  rw [← hv]
  unfold norm
  ring

theorem det_bound (ha : 1 ≤ a) (hn : 0 < N) (hu : norm a u = N) (hv : norm a v = N) :
    |det u v| ≤ N := by
  have hh := norm_identity a u v
  rw [hu,hv] at hh
  have he : |det u v|^2 ≤ N^2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (dot a u v),mul_le_mul_of_nonneg_right ha (sq_nonneg (det u v))]
  nlinarith [abs_nonneg (det u v)]

theorem norm_injective (hn : 0 < N) (hv : norm a v = N)
    (hd : det u v = det w v) (hp : dot a u v = dot a w v) : u = w := by
  have h₁ : norm a v * u.1 = dot a u v * v.1 + a * det u v * v.2 := by unfold norm dot det;ring
  have h₂ : norm a v * u.2 = dot a u v * v.2 - det u v * v.1 := by unfold norm dot det;ring
  rw [hp,hd] at h₁ h₂
  apply Prod.ext
  · apply mul_left_cancel₀ (show norm a v ≠ 0 from hv.symm ▸ hn.ne')
    rw [h₁];unfold norm dot det;ring
  · apply mul_left_cancel₀ (show norm a v ≠ 0 from hv.symm ▸ hn.ne')
    rw [h₂];unfold norm dot det;ring

end Matrices.BinaryNorm
