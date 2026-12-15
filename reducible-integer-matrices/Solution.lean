module

public import Matrices.MainResults
public import Matrices.UpdatedResults

public section

namespace MatrixCounting
open Matrices Filter Real
open scoped Topology

/-- Theorem 1. Leading term, error and exceptions to the linear factor with symmetric complement. -/
theorem reducible {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ∃ c : ℝ, 0 < c ∧
      (b = .ball → c = n * ((n:ℝ)-1) * planeBall n * planeBall (n^2-n+1) /
        (2 * (riemannZeta n).re)) ∧
      ((fun T => (reducibleCount n b T : ℝ) - c * T^(n^2-n+1) * log T)
        =O[atTop] (fun T : ℝ => T^(n^2-n+1))) ∧
      ((fun T => (exceptionalLineCount n b T : ℝ))
        =O[atTop] (fun T : ℝ => T^(n^2-n+1))) :=
  by
    obtain ⟨h,e,hc⟩ := theorem_one hn b
    exact ⟨_,hc,fun hb => by subst b; exact (theorem_one_constant hn .ball).2,h,e⟩

/-- Theorem 1. Removing matrices with an integer eigenvalue. -/
theorem without_integer_root {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun T => ((reducibleCount n b T : ℝ) - eigenvalueCount n b T) /
        (T^(n^2-2*n+4) * log T)) atTop (𝓝 c) ∧
      Tendsto (fun T => (goodPatternCount n ![2,n-2] b T true : ℝ) /
        ((reducibleCount n b T : ℝ) - eigenvalueCount n b T)) atTop (𝓝 1) :=
  ⟨_, theorem_one_quadratic hn b⟩

/-- Theorem 2. Both factorization conventions and the full product Galois action. -/
theorem factor_degrees {n r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hs : (∑ i, k i) = n) (b : Body) :
    ∀ irr : Bool,
      ((fun T => (patternCount n k b T irr : ℝ))
        =Θ[atTop] (fun T : ℝ => T^(n^2-crossDegree k)*(log T)^(r-1))) ∧
      Tendsto (fun T => (goodPatternCount n k b T irr : ℝ) / patternCount n k b T irr)
        atTop (𝓝 1) :=
  theorem_two hr k hk hs b

/-- Lemma 4. Powers of a single irreducible. -/
theorem pure_powers {n k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hn : n = k*m) (b : Body) :
    (fun T => (irreduciblePowerCount n k m b T : ℝ)) =O[atTop]
      (fun T : ℝ => T^(n^2-2*n+3)*log T) :=
  lemma_four hk hm hn b

/-- Theorem 6. The Frobenius ball constant for characteristic polynomials factoring over ℚ into two distinct monic irreducibles of degrees 2 and n−2. -/
theorem quadratic_ball {l : ℕ} (hl : 2 ≤ l) :
    let n := 2+l
    Tendsto (fun T => (patternCount n ![2,l] .ball T true : ℝ) /
      (T^(n^2-2*l) * log T)) atTop
      (𝓝 (2 * (n:ℝ) * l * (1 / (n:ℝ) * n.choose 2 *
        (planeBall (n-1) * planeBall n * (riemannZeta 2).re /
          (planeBall 1 * planeBall 2 * (riemannZeta ↑(n-1)).re * (riemannZeta n).re))) *
        planeBall (n^2-2*l) / (if l = 2 then (2:ℝ) else 1))) :=
  by
    dsimp only
    have h := (theorem_six hl .ball).1
    rw [quadraticCoefficient, quadraticDensity, quadraticMultiplicity,
      quadraticVolume_ball, planeConstant_formula (by omega),
      realZetaNat_eq (n := 2) (by omega), realZetaNat_eq (n := 2+l-1) (by omega),
      realZetaNat_eq (n := 2+l) (by omega)] at h
    convert h using 3 <;> push_cast <;> ring

/-- Section 7. A typical reducible matrix has exactly one rational eigenline. -/
theorem unique_line {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    Tendsto (fun T => (uniqueLineCount n b T : ℝ) / reducibleCount n b T)
      atTop (𝓝 1) :=
  (line_height_law hn b).1

theorem exceptional {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ∃ c : ℝ, 0 < c ∧
      ((fun T => (reducibleCount n b T : ℝ) - c * T^(n^2-n+1) * log T)
        =O[atTop] (fun T : ℝ => T^(n^2-n+1))) ∧
      ((fun T => (exceptionalCount n b T : ℝ) - c * T^(n^2-n+1) * log T)
        =O[atTop] (fun T : ℝ => T^(n^2-n+1))) :=
  ⟨_, (theorem_one hn b).2.2, (theorem_one hn b).1, theorem_eight hn b⟩

theorem quartic (b : Body) :
    (fun T => (exceptionalCount 4 b T : ℝ) - reducibleCount 4 b T)
      =Θ[atTop] (fun T : ℝ => T^13) :=
  (theorem_eight_quartic b 1 zero_lt_one).1

theorem cubic (b : Body) (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount 3 b T : ℝ) - reducibleCount 3 b T)
      =O[atTop] (fun T : ℝ => T^(6+ε)) :=
  theorem_eight_cubic b ε he

theorem higher {n : ℕ} (hn : 5 ≤ n) (b : Body) (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount n b T : ℝ) - reducibleCount n b T)
      =O[atTop] (fun T : ℝ => T^(((n^2-n+1:ℕ):ℝ)-1/2+ε)) :=
  theorem_eight_higher hn b ε he

end MatrixCounting
