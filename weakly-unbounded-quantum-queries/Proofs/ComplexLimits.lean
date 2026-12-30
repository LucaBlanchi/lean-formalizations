module

public import Proofs.FixedRegister
import Mathlib.Tactic.Positivity

/-! The doubled dimension changes the logarithmic denominator by one. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Real Filter Topology

theorem doubled_log {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1)) :
    Tendsto (fun n => logb 2 (↑(2*D n : ℕ) : ℝ)/logb 2 n) atTop (𝓝 1) := by
  have ht := (logn_top.const_div_atTop 1).add hl
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [hD,eventually_ge_atTop 1] with n hn h
  have hp : 0 < D n := by omega
  simp only [Nat.cast_mul,Nat.cast_ofNat,logb_mul (by norm_num : (2:ℝ) ≠ 0)
    (by positivity : (D n:ℝ) ≠ 0),log_two,add_div]

theorem complex_interval_limit {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1))
    (M : ∀ n : ℕ, Model (Fin n)) (lower : ∀ᶠ n in atTop, complexRegister (Fin n) ≤ M n)
    (upper : ∀ᶠ n in atTop, M n ≤ complexDimension (D n) (Fin n)) :
    Tendsto (fun n : ℕ => comparison (M n)/logb 2 n) atTop (𝓝 (1/2)) := by
  refine space_limit (D:=fun n => 2*D n) (hD.mono fun n h => by omega)
    (doubled_log hD hl) M ?_ ?_
  · exact lower.mono fun n h => (pure_compile _).trans h
  · exact upper.mono fun n h => h.trans (dimension_real _ _)

end WeakQueries
