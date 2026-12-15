module

public import PrescribedProof

public section
namespace PrescribedCounting
open Matrices Matrices.Prescribed Polynomial Filter

theorem uniform (n : ℕ) :
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ f : ℤ[X], f.Monic → f.natDegree = n →
    ∀ {T : ℝ}, 2 ≤ T → (count n (f.map (Int.castRingHom ℚ)) T : ℝ) ≤
      C * T^((n:ℝ)*(n-1)/2+ε) :=
  uniform_bound n

theorem columns (n : ℕ) :
  ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ {r : ℕ} (F : Factors n r) (w : Columns n r)
    {T : ℝ}, 2 ≤ T → (typeCount F w T : ℝ) ≤
      C * T^(exponent F w) * Real.log (2*T)^b *
        ∏ i, (((orderIndex (F.p i)).divisors.card : ℝ)^b) :=
  type_bound n

theorem multiplicities {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      T^((n:ℝ)^2-2*n+2-ε) ≤ ((boxWith n T notDiagonalizable).card:ℝ) ∧
      (boxWith n T notDiagonalizable).card ≤ (boxWith n T repeated).card ∧
      ((boxWith n T repeated).card:ℝ) ≤ T^((n:ℝ)^2-2*n+2+ε) :=
  corollary_two hn he

theorem conjugacy (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} (F : Factors n r) (A : Mat n),
      A.charpoly = F.poly → ∀ {T : ℝ}, 2 ≤ T →
        (classCount A T : ℝ) ≤ C * T^((exponent F (F.profile A) : ℝ) + ε) :=
  class_bound n he

end PrescribedCounting
