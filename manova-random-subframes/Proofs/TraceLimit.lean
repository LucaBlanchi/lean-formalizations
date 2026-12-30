module

public import Proofs.TraceDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

open Filter Topology

theorem trace_limit
    (I J : ℕ → Type) [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (J n)] [∀ n, Nonempty (I n)]
    (F : ∀ n, Matrix (J n) (I n) ℂ) (r : ℕ → ℝ)
    (γ : ℝ) (hg : 0 < γ) (hr : ∀ n, 0 < r n)
    (hγ : ∀ n, (Fintype.card (J n):ℝ) = r n*Fintype.card (I n))
    (hr' : Tendsto r atTop (𝓝 γ))
    (he : ∀ n, rt ((F n)ᴴ*F n) = Fintype.card (I n)) :
    Tendsto (fun n => deviation (r n) (F n) / Fintype.card (I n)) atTop (𝓝 0) ↔
    Tendsto (fun n => traceDefect (r n) (F n) / Fintype.card (I n)) atTop (𝓝 0) := by
  let D := fun n => deviation (r n) (F n) / Fintype.card (I n)
  let T := fun n => traceDefect (r n) (F n) / Fintype.card (I n)
  have hD (n) : 0 ≤ D n := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hT (n) : 0 ≤ T n := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have hh (n) := trace_bound (F n) (r n) (hr n) (hγ n) (he n)
  constructor
  · intro hd
    have hu := ((((hr'.const_mul 4).mul hd).sqrt).div hr' hg.ne')
    refine squeeze_zero hT ?_ (by simpa using hu)
    intro n
    have hn : (0:ℝ) < Fintype.card (I n) := by positivity
    have ht := (hh n).2
    rw [hγ n] at ht
    rw [Pi.div_apply,le_div_iff₀ (hr n),Real.le_sqrt (mul_nonneg (hT n) (hr n).le)
      (mul_nonneg (mul_nonneg (by norm_num) (hr n).le) (hD n))]
    unfold D T;field_simp;linarith
  intro ht
  refine squeeze_zero hD ?_ (by simpa using hr'.mul ht)
  intro n
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (hh n).1 (by positivity)

end ManovaMoments
