module

public import Proofs.Energy
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith

/-! Discrete coefficient extraction; no contour integral needed. -/
@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped Matrix.Norms.L2Operator

theorem fft {n t r : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w n) (ht : t < n) (hr : r < n) :
    ∑ s ∈ range n, (w^t / w^r)^s = if t=r then (n:ℂ) else 0 := by
  have hn := (Nat.zero_le _).trans_lt hr
  have hw0 := pow_ne_zero r (hw.ne_zero hn.ne')
  split_ifs with h
  · simp [h, div_self hw0]
  have hb : (w^t/w^r)^n = 1 := by
    rw [div_pow,pow_right_comm w t,pow_right_comm w r,hw.pow_eq_one];simp
  have hx : w^t/w^r ≠ 1 := fun e => h (hw.pow_inj ht hr ((div_eq_one_iff_eq hw0).mp e))
  exact (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr hb))).resolve_right (sub_ne_zero.mpr hx)

theorem coeff_bound {n r : ℕ} (hr : r < n) (a : ℕ → ℂ) (C : ℝ)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1/100 → ‖∑ t ∈ range n, z^t * a t‖ ≤ C) :
    ‖a r‖ ≤ 100^r*C := by
  have hn : n ≠ 0 := by omega
  let w := Complex.exp (2 * Real.pi * Complex.I / n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn
  have hnorm := hw.norm'_eq_one hn
  let x : ℂ := 1/100
  have hx : ‖x‖ = 1/100 := by norm_num [x]
  have e : ∑ s ∈ range n, ((w^r)^s)⁻¹ * (∑ t ∈ range n, (x*w^s)^t * a t) =
      (n:ℂ) * (x^r * a r) := by
    simp only [Finset.mul_sum]
    rw [sum_comm]
    have aux (t : ℕ) (ht : t ∈ range n) :
        ∑ s ∈ range n, ((w^r)^s)⁻¹ * ((x*w^s)^t * a t) =
        (if t=r then (n:ℂ) else 0)*(x^t*a t) := by
      rw [← fft hw (mem_range.mp ht) hr,Finset.sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_pow,pow_right_comm w s,div_pow,div_eq_mul_inv]
      ring
    rw [sum_congr rfl aux]
    simp [ite_mul,mem_range.mpr hr]
  have he : ‖(n:ℂ) * (x^r * a r)‖ ≤ n * C := by
    rw [←e]
    refine (norm_sum_le _ _).trans ?_
    have z (s : ℕ) : ‖x*w^s‖ ≤ 1/100 := by simp [hnorm,hx]
    apply (sum_le_sum (s:=range n) (g:=fun _ => C) ?_).trans
    · simp
    intro s _
    rw [norm_mul,norm_inv,norm_pow,norm_pow,hnorm,one_pow,one_pow,inv_one,one_mul]
    exact h _ (z s)
  rw [norm_mul,Complex.norm_natCast,norm_mul,norm_pow,hx] at he
  have hh := le_of_mul_le_mul_left he (by positivity : 0 < (n:ℝ))
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at hh
  exact hh

end ManovaMoments
