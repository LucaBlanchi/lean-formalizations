module

public import Proofs.Uncenter
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ManovaMoments
open PowerSeries Finset

def excess (γ p : ℝ) (k : ℕ) := raw γ p 0 * raw γ p (k+2) -
  C (1-γ:ℂ)*raw γ p 1*raw γ p (k+1)

theorem excess_rel (γ p : ℝ) (k : ℕ) :
    excess γ p k = X*(excess γ p (k+1)+C (coeffA γ p)*excess γ p k+
      if k=0 then 0 else C (bernVar γ*bernVar p)*excess γ p (k-1)) := by
  unfold excess
  conv => lhs;lhs;rhs; rw [raw_step γ p (k+1)]
  conv => lhs;rhs;rhs; rw [raw_step γ p k]
  cases k with
  | zero =>
    simp only [secDiag,bernVar,ite_true,ite_false,Nat.succ_ne_zero,map_mul]
    ring
  | succ k =>
    simp only [secDiag,ite_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
    ring

theorem excess_zero (γ p : ℝ) (k : ℕ) : excess γ p k = 0 := by
  apply PowerSeries.ext
  intro r
  rw [map_zero]
  induction r generalizing k with
  | zero => rw [excess_rel,coeff_zero_X_mul]
  | succ r ih =>
    rw [excess_rel,coeff_succ_X_mul,map_add,map_add,coeff_C_mul,ih,ih]
    split <;> simp only [map_zero,coeff_C_mul,ih,mul_zero,add_zero]

theorem raw_one (γ p : ℝ) :
    raw γ p 0*raw γ p 1 = X * (C (1-γ:ℂ)*raw γ p 1*raw γ p 1+
      C (coeffA γ p)*raw γ p 0*raw γ p 1+C ((γ:ℂ)*bernVar p)*raw γ p 0^2) := by
  have he := sub_eq_zero.mp (show raw γ p 0 * raw γ p 2 -
      C (1-γ:ℂ)*raw γ p 1*raw γ p 1 = 0 from excess_zero γ p 0)
  conv => lhs; rhs; rw [raw_step γ p 0]
  simp only [secDiag,ite_true]
  linear_combination X * he

theorem quadratic_identity {R : Type} [CommRing R] (q r g p t : R)
    (h : q = 1+t*(r+p*q))
    (h' : q*r = t*((1-g)*r*r+(p+g*(1-2*p))*q*r+(g*(p*(1-p)))*q^2)) :
    g*(q-1)*(1+g*(q-1)) = t*(g+g*(q-1))*(p+g*(q-1)) := by
  have e : q*(q-1)-t*p*q^2 = (1-g)*(q-1)^2+(g-p)*t*q*(q-1) := by
    linear_combination (q-(1-g)*(q-1+t*(r+p*q))-(g-p)*t*q)*h + t*h'
  linear_combination g * e

def transform (γ p : ℝ) := C (γ:ℂ)*(raw γ p 0-1)

theorem reference_quadratic (γ p : ℝ) : constantCoeff (transform γ p) = 0 ∧
    transform γ p*(1+transform γ p) = X*(C (γ:ℂ)+transform γ p)*(C (p:ℂ)+transform γ p) := by
  constructor
  · simp [transform,raw,uncenter_zero,jacobi]
  apply quadratic_identity _ _ _ _ _ (raw_zero γ p)
  simpa only [coeffA,mainDiag,bernVar,skew,map_mul,map_add,map_one,map_sub,map_ofNat] using raw_one γ p

end ManovaMoments
