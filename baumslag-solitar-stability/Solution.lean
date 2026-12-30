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

open Matrix
open scoped Matrix ComplexOrder

theorem rankLogarithmic (K : Type*) [Field K] (q : ℤ) (hq : 2 ≤ q.natAbs) (b : ℝ) (hb : b < log q.natAbs/8) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (_ : DecidableEq Y) (A T : (Matrix Y Y K)ˣ),
      rankDist (T*A) (A^q*T) ≤ δ ∧
      ∀ C S : (Matrix Y Y K)ˣ, S*C = C^q*S →
        b ≤ log (1/δ) * (rankDist A C + rankDist T S) := by
  exact rankObstruction K q hq b hb

theorem schattenLogarithmic (q : ℤ) (hq : 2 ≤ q.natAbs) (p : ℝ) (hp : 1 ≤ p)
    (b : ℝ) (hb : b < log q.natAbs / (4*p)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (_ : DecidableEq Y) (A T : unitary (Matrix Y Y ℂ)),
      schatten p (T*A) (A^q*T) ≤ δ ∧
      ∀ C S : unitary (Matrix Y Y ℂ), S*C = C^q*S →
        b ≤ log (1/δ) * (schatten p A C + schatten p T S) := by
  exact schattenObstruction q hq p hp b hb

end BSStability
