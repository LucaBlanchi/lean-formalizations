module

public import Proofs.RestrictedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform sharp order of the high-accuracy decision cost subject to
the exact degree-n/2 sums-of-squares constraint. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset Code Real Filter Topology
open scoped Classical

theorem uniform_sos {ε₀ : ℝ} (he : 0 < ε₀) (he' : ε₀ < 1/10) :
    ∃ c : ℝ,0 < c ∧ ∀ᶠ n : ℕ in atTop,4 ∣ n → ∀ ε : ℝ,0 < ε → ε ≤ ε₀ →
      ∃ q,IsGreatest (restrictedCosts n ε) q ∧
        (n:ℝ)/2+c*min (n:ℝ) (√(n*log (1/ε))) ≤ q ∧
        (q:ℝ) ≤ n/2+2*min (n:ℝ) (√(n*log (1/ε))) := by
  let η := (1-10*ε₀)/12
  let c := min (1/100) (η^2/(1024*exp 25))
  have hη : 0 < η := by unfold η;linarith
  have hc : 0 < c := by unfold c;positivity
  have ht : 1024*exp 25*c ≤ η^2 := by
    rw [mul_comm,←le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ⌈2*(256+(1/c)^2)⌉₊] with n hn
  rintro ⟨k,hk⟩ ε hp hp'
  have hu := (Nat.le_ceil (2*(256+(1/c)^2))).trans (Nat.cast_le.mpr hn)
  have heq : (n:ℝ) = 2*((2*k:ℕ):ℝ) := by rw [hk];push_cast;ring
  have hn' : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by nlinarith [sq_nonneg (1/c)])
  have hnc : 1 ≤ c*√((2*k:ℕ):ℝ) := by
    rw [mul_comm,←div_le_iff₀ hc,le_sqrt (by positivity) (by positivity)]
    linarith
  obtain ⟨f,hf⟩ := Window.hard (n:=2*k) (by nlinarith [sq_nonneg (1/c)]) hp hp' hη
    (by unfold η;linarith) (by unfold η;linarith) hc (min_le_left _ _) ht hnc
  exact restricted_max (restricted_lower hk.symm hp.le (by linarith) hc f hf) _
    (Window.easy _ hn' hp (by linarith))

end ParityComposition
