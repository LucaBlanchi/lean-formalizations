module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Matrices.Quartic
open Polynomial
noncomputable section

/-- Polynomial approximation to one nonsingular branch, to arbitrary fixed precision. -/
theorem curve_approx (p c₀ : ℤ) (hp : IsCoprime (54*c₀) p) (R : ℤ[X]) (k : ℕ) :
    ∃ F : ℤ[X], ∀ x c : ℤ, p ∣ c-c₀ → R.eval x = 27*c^2 →
      p^(k+1) ∣ c-F.eval x := by
  induction k with
  | zero =>
    refine ⟨C c₀,?_⟩
    intro x c h _
    simpa using h
  | succ k ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨r,z,hr⟩ := hp.pow_right (n:=k+2)
    refine ⟨C c₀+C r*(R-C (27*c₀^2)-C 27*(F-C c₀)^2),?_⟩
    intro x c h he
    have hd := hF x c h he
    have hh : p ∣ c+F.eval x-2*c₀ := by
      rw [show c+F.eval x-2*c₀=(c-c₀)+(c-c₀)-(c-F.eval x) by ring]
      exact dvd_sub (dvd_add h h) (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hd)
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_pow,he]
    rw [show c-(c₀+r*(27*c^2-27*c₀^2-27*(F.eval x-c₀)^2)) =
        (c-c₀)*z*p^(k+2) - 27*r*((c-F.eval x)*(c+F.eval x-2*c₀)) by
      linear_combination -(c-c₀)*hr]
    refine dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right ?_ _)
    rw [pow_succ p (k+1)]
    exact mul_dvd_mul hd hh

end
end Matrices.Quartic
