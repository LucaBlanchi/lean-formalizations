module

public import Proofs.Curvature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

theorem slope_bound (g : ℕ → ℝ) (i j k : ℕ) (hij : i ≤ j) (c : ℝ)
    (h : ∀ a, i ≤ a → a < j → (k:ℝ) * |g (a+1) - g a| ≤ c) :
    (k:ℝ)*|g j-g i| ≤ c*(j-i:ℝ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [show g (j+1)-g i=g (j+1)-g j+(g j-g i) by ring]
    have he := mul_le_mul_of_nonneg_left (abs_add_le (g (j+1)-g j) (g j-g i)) (Nat.cast_nonneg k)
    rw [Nat.cast_succ];linarith [h j hij (Nat.lt_succ_self j),ih (fun a l r => h a l (by omega))]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {w : ι → ℝ} {f : Finset ι → ℝ} {k i j : ℕ}

theorem Controlled.slope (hc : Controlled w f) (hij : i ≤ j) (hj : j < Fintype.card ι)
    (hk : k ≤ 2*j) :
    (k:ℝ)*|dStep (ave f) j - dStep (ave f) i| ≤ 24*((∑ a, w a)/Fintype.card ι)*(j-i:ℝ) := by
  let c := (∑ a, w a)/Fintype.card ι
  have hc' : 0 ≤ c := (abs_nonneg _).trans (hc.first hj)
  by_cases hab : j ≤ 2*i
  · apply slope_bound _ _ _ _ hij
    intro a ha hb
    rw [abs_sub_comm]
    have hka : (k:ℝ) ≤ 4*((a:ℝ)+1) := by exact_mod_cast (by omega : k ≤ 4*(a+1))
    have ht := hc.second (by omega : a+1 < Fintype.card ι)
    exact (mul_le_mul_of_nonneg_right hka (abs_nonneg _)).trans (by linarith)
  have he : |dStep (ave f) j - dStep (ave f) i| ≤ c+c :=
    (abs_sub _ _).trans (add_le_add (hc.first hj) (hc.first (by omega)))
  have hh : (k:ℝ)+4*(i:ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast (by omega : k+4*i ≤ 4*j)
  change _ ≤ 24*c*_
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)).trans (by
    linarith [mul_le_mul_of_nonneg_right hh hc',mul_nonneg (Nat.cast_nonneg k) hc'])

theorem Controlled.remainder (hc : Controlled w f) (hk : k < Fintype.card ι) (hi : i ≤ Fintype.card ι) :
    (k:ℝ)*|ave f i-ave f k-((i:ℝ)-k)*dStep (ave f) k| ≤
      24*((∑ a, w a)/Fintype.card ι)*(i-k:ℝ)^2 := by
  let g := fun j : ℕ => ave f j - (j:ℝ)*dStep (ave f) k
  let c := 24*((∑ a, w a)/Fintype.card ι)
  have hc' : 0 ≤ c := mul_nonneg (by norm_num) ((abs_nonneg _).trans (hc.first hk))
  have hg (j : ℕ) : g (j+1)-g j=dStep (ave f) j - dStep (ave f) k := by
    unfold g dStep;rw [Nat.cast_succ];ring
  rw [show ave f i-ave f k-((i:ℝ)-k)*dStep (ave f) k = g i - g k by unfold g;ring]
  rcases le_total k i with h|h
  · rw [sq,←mul_assoc]
    apply slope_bound _ _ _ _ h
    intro a ha hb
    rw [hg]
    exact (hc.slope ha (by omega) (by omega : k ≤ 2*a)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr hb.le) le_rfl) hc')
  rw [abs_sub_comm,←neg_sub (k:ℝ) i,neg_sq,sq,←mul_assoc]
  apply slope_bound _ _ _ _ h
  intro a ha hb
  rw [hg,abs_sub_comm]
  exact (hc.slope hb.le hk (by omega : k ≤ 2*k)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (by exact_mod_cast ha) _) hc')

end ManovaMoments
