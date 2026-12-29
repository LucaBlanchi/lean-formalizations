module

public import Proofs.Pair
public import Mathlib.RingTheory.PowerSeries.Basic

/-! Identification of the reference moment sequence by the MANOVA quadratic. -/
@[expose] public section
noncomputable section
namespace ManovaMoments
open PowerSeries Finset

def uncenter (p : ℝ) (f : ℕ → ℂ) (r : ℕ) :=
  ∑ k ∈ range (r+1), (r.choose k:ℂ) * (p:ℂ)^k * f (r-k)

theorem uncenter_zero (p : ℝ) (f : ℕ → ℂ) : uncenter p f 0 = f 0 := by simp [uncenter]

theorem uncenter_succ (p : ℝ) (f : ℕ → ℂ) (r : ℕ) :
    uncenter p f (r+1) = uncenter p (fun n => f (n+1)) r + p * uncenter p f r := by
  let g (k : ℕ) := (r.choose k:ℂ) * (p:ℂ)^k * f (r+1-k)
  have he (k : ℕ) :
      ((r+1).choose (k+1):ℂ) * (p:ℂ)^(k+1) * f (r+1-(k+1)) =
      g (k+1) + p*((r.choose k:ℂ)*(p:ℂ)^k*f (r-k)) := by
    simp only [g,Nat.choose_succ_succ,Nat.cast_add,pow_succ,Nat.add_sub_add_right]
    ring
  have h0 : ∑ k ∈ range (r+1), g k = uncenter p (fun n => f (n+1)) r := by
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    simp [g,show r+1-k=r-k+1 by omega]
  have h1 : (∑ k ∈ range (r+1), g (k+1)) + g 0 = uncenter p (fun n => f (n+1)) r := by
    rw [←sum_range_succ',sum_range_succ,h0,show g (r+1) = 0 by simp [g],add_zero]
  rw [uncenter,sum_range_succ']
  simp_rw [he]
  rw [sum_add_distrib,←mul_sum,add_right_comm,←h1]
  simp [g,uncenter]

def raw (γ p : ℝ) (k : ℕ) := PowerSeries.mk (uncenter p (fun r => jacobi γ p r k))
def coeffA (γ p : ℝ) : ℂ := p + mainDiag γ p

theorem raw_zero (γ p : ℝ) :
    raw γ p 0 = 1 + X * (raw γ p 1 + C (p:ℂ)*raw γ p 0) := by
  apply PowerSeries.ext
  intro r
  cases r with
  | zero => simp [raw,uncenter_zero,jacobi]
  | succ r =>
    rw [map_add,coeff_one,ite_eq_right (by omega),zero_add,coeff_succ_X_mul,map_add,coeff_C_mul]
    simp only [raw,coeff_mk,uncenter_succ,jacobi]

theorem raw_step (γ p : ℝ) (k : ℕ) :
    raw γ p (k+1) = X * (raw γ p (k+2) + C (coeffA γ p)*raw γ p (k+1) +
      C (secDiag γ p k) * raw γ p k) := by
  apply PowerSeries.ext
  intro r
  cases r with
  | zero => simp [raw,uncenter_zero,jacobi]
  | succ r =>
    rw [coeff_succ_X_mul,map_add,map_add,coeff_C_mul,coeff_C_mul]
    simp only [raw,coeff_mk,uncenter_succ,jacobi]
    simp only [uncenter,Finset.mul_sum,←Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold coeffA
    ring

end ManovaMoments
