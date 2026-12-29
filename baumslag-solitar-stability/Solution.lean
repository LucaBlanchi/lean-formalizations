module
public import Proofs

@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical Real Filter Topology

theorem witness (q : ℤ) (hq : 2 ≤ q.natAbs) (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (A T : Perm Y),
      dist (T*A) (A^q*T) ≤ (q.natAbs:ℝ) / ((q.natAbs:ℝ)^n-1) ∧ error A T n = 1 := by
  exact finite q hq n hn he

theorem logarithmic (q : ℤ) (hq : 2 ≤ q.natAbs) (b : ℝ) (hb : b < log q.natAbs/4) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), b ≤ log (1/δ) * SR q δ := by
  exact lower q hq b hb

theorem noPolynomial (q : ℤ) (hq : 2 ≤ q.natAbs) (α C : ℝ) (ha : 0 < α) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), C * δ^α < SR q δ := by
  exact not_poly q hq α C ha

theorem comparison (q : ℤ) {δ : ℝ} (hd : 0 ≤ δ) : W q δ ≤ SR q δ := by
  exact compare q hd

theorem optimal (q : ℤ) (hq : 2 ≤ q.natAbs) :
    Tendsto (fun δ : ℝ => log (1/δ) * W q δ) (𝓝[>] 0) (𝓝 (log q.natAbs/4)) := by
  exact rate q hq

end BSStability
