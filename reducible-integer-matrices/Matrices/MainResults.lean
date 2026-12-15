module

public import Matrices.LatticeFiber
public import Matrices.PurePowerBound
public import Matrices.LowHeightDecay
public import Matrices.OrthogonalStatisticsAllR
public import Matrices.LineDistribution
public import Matrices.LineMain
public import Matrices.QuadraticMain
public import Matrices.QuadraticDistribution
public import Matrices.PatternOrder
public import Matrices.GaloisProportion
public import Matrices.IntrinsicSection
public import Matrices.ZetaConstants

@[expose] public section


/-! # Counting integer matrices with reducible characteristic polynomial

The parameters are real radii tending to infinity. Both choices of `Body` use the
same counting functions. The second parameter of `quadraticCoefficient` selects
the body, and its first parameter is the degree of the complementary factor.
-/

namespace Matrices
open Real Filter MeasureTheory Metric Submodule
open scoped Topology

/-- Theorem 1. The error in the count and the exceptional set for the
linear factor with full symmetric complement have the same order bound. -/
theorem theorem_one {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    ((fun T => (reducibleCount n b T : ℝ) - lineConstant n b * T^(n^2-n+1) * log T)
      =O[atTop] (fun T : ℝ => T^(n^2-n+1))) ∧
    ((fun T => (exceptionalLineCount n b T : ℝ))
      =O[atTop] (fun T : ℝ => T^(n^2-n+1))) ∧
    0 < lineConstant n b :=
  ⟨reducibleCount_asymptotic hn b, exceptionalLineCount_isBigO hn b,
    lineConstant_pos (by omega) b⟩

/-- Theorem 1. The sphere carries surface area measure. The section consists
of the matrices preserving the line through the point on the sphere. -/
theorem theorem_one_constant {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    lineConstant n b = ((n:ℝ)-1) / (2 * (riemannZeta n).re) *
      (∫ u : sphere (0 : RealVector n) 1, intrinsicSectionVolume b (ℝ ∙ u.val)
        ∂(volume : Measure (RealVector n)).toSphere) ∧
    lineConstant n .ball =
      n * ((n:ℝ)-1) * planeBall n * planeBall (n^2-n+1) / (2 * (riemannZeta n).re) := by
  refine ⟨?_,lineConstant_ball_eq_zeta (by omega)⟩
  rw [lineConstant_eq_zeta (by omega),lineAngularMass_intrinsic (by omega)]
  ring

/-- Theorem 1. The secondary term counts reducible characteristic polynomials
without an integer root. Almost all have the full quadratic product action. -/
theorem theorem_one_quadratic {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    0 < quadraticCoefficient (n-2) b ∧
    Tendsto (fun T => ((reducibleCount n b T : ℝ) - eigenvalueCount n b T) /
      (T^(n^2-2*n+4) * log T)) atTop (𝓝 (quadraticCoefficient (n-2) b)) ∧
    Tendsto (fun T => (goodPatternCount n ![2,n-2] b T true : ℝ) /
      ((reducibleCount n b T : ℝ) - eigenvalueCount n b T)) atTop (𝓝 1) := by
  refine ⟨quadraticCoefficient_pos (by omega) b,?_,quadratic_galois_proportion hn b⟩
  obtain ⟨l,rfl⟩ : ∃ l : ℕ, n = 2+l := ⟨n-2,by omega⟩
  have he : (2+l)^2-2*(2+l)+4 = (2+l)^2-2*l := by
    have hh : 2*(2+l) ≤ (2+l)^2 := by nlinarith
    omega
  rw [show 2+l-2 = l by omega,he]
  exact quadratic_remainder_limit (by omega) b

/-- Theorem 2. `irr = true` prescribes irreducible factors and `irr = false`
allows arbitrary pairwise coprime monic factors. The numerator excludes all
factorizations without full product action on the respective root sets. -/
theorem theorem_two {n r : ℕ} (hr : 2 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hs : (∑ i, k i) = n) (b : Body) :
    ∀ irr : Bool,
      ((fun T => (patternCount n k b T irr : ℝ))
        =Θ[atTop] (fun T : ℝ => T^(n^2-crossDegree k)*(log T)^(r-1))) ∧
      Tendsto (fun T => (goodPatternCount n k b T irr : ℝ) / patternCount n k b T irr)
        atTop (𝓝 1) :=
  fun irr => ⟨pattern_count_isTheta n hr k hk hs b irr,
    (product_galois_proportion n (by omega) k hk hs b irr).2⟩

/-- Lemma 3. The normalized average over a single projection fiber.
The quotient is represented by the orthogonal complement. -/
alias lemma_three := lattice_fiber

/-- Lemma 4. Pure powers of an irreducible polynomial. -/
theorem lemma_four {n k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hn : n = k*m) (b : Body) :
    (fun T => (irreduciblePowerCount n k m b T : ℝ)) =O[atTop]
      (fun T : ℝ => T^(n^2-2*n+3)*log T) :=
  irreduciblePowerCount_isBigO hk hm hn b

/-- Lemma 5. The indexing of `lowHeightFamily` starts with block sizes
one and one. Finiteness is explicit since the count uses `Set.ncard`. -/
theorem lemma_five {k l : ℕ} (hk : 2 ≤ k) (hl : k ≤ l) (b : Body)
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ T in atTop, (lowHeightFamily (k-1) (l-1) b ε T).Finite) ∧
    ((fun T => ((lowHeightFamily (k-1) (l-1) b ε T).ncard:ℝ)) =o[atTop]
      (fun T : ℝ => T^((k+l)^2-k*l) * log T)) := by
  refine ⟨(lowHeight_decay (k-1) (l-1) b hε zero_lt_one).mono (fun _ h => h.1),?_⟩
  have he := lowHeight_isLittleO (k-1) (l-1) b hε
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.sub_add_cancel (by omega : 1 ≤ l)] using he

/-- Theorem 6 and the height law in §6. The empirical distribution weights
each invariant quadratic plane equally, including both planes when l = 2. -/
theorem theorem_six {l : ℕ} (hl : 2 ≤ l) (b : Body) :
    Tendsto (fun T => (patternCount (2+l) ![2,l] b T true : ℝ) /
      (T^((2+l)^2-2*l) * log T)) atTop (𝓝 (quadraticCoefficient l b)) ∧
    quadraticVolume l .ball = planeBall ((2+l)^2-2*l) ∧
    ∀ x : ℝ, Tendsto (fun T => quadraticCDF hl b T x)
      atTop (𝓝 (min 1 (max 0 (x/(2*l))))) :=
  ⟨quadratic_limit hl b,quadraticVolume_ball l,quadratic_height_distribution hl b⟩

/-- Theorem 6. The Grassmannian carries invariant probability. Its integrand
is the intrinsic Euclidean volume of the section preserving the plane. -/
theorem theorem_six_constant {l : ℕ} (hl : 2 ≤ l) (b : Body) :
    let n := 2+l
    0 < quadraticCoefficient l b ∧
    quadraticCoefficient l b = 2 * (n:ℝ) * l * planeConstant n *
      (∫ W : PlaneSpace n, intrinsicSectionVolume b W.carrier ∂planeProbability n) /
        (if l = 2 then (2:ℝ) else 1) ∧
    IsProbabilityMeasure (planeProbability n) ∧
    (∀ e : Rotation n, MeasurePreserving (rotatePlane e) (planeProbability n) (planeProbability n)) ∧
    planeConstant n = 1 / (n:ℝ) * n.choose 2 *
      (planeBall (n-1) * planeBall n * realZetaNat 2 /
        (planeBall 1 * planeBall 2 * realZetaNat (n-1) * realZetaNat n)) := by
  dsimp only
  refine ⟨quadraticCoefficient_pos hl b,?_,planeProbability_isProbability (by omega),
    planeProbability_rotation,planeConstant_formula (by omega)⟩
  rw [quadraticCoefficient,quadraticDensity,quadraticVolume_intrinsic,quadraticMultiplicity]
  split <;> push_cast <;> ring

/-- Lemma 7. Both bounds count primitive vectors with both signs.
The constant is uniform in the radius and the tail parameter. -/
theorem lemma_seven {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
      let ρ := R^(((n-1:ℕ):ℝ)⁻¹)
      let V := (primitiveVectors n (2*R)).filter
        (fun v => R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*R)
      (∀ s : ℝ, 1 ≤ s →
        ((V.filter (fun v => s*ρ < orthogonalLastMinimum v)).card:ℝ)
          ≤ C*R^n*s^(-orthogonalTailExponent n)) ∧
      ∑ v ∈ V, orthogonalLastMinimum v ≤ C*R^n*ρ := by
  obtain ⟨C,hC,h⟩ := orthogonal_shell_all_radii hn
  refine ⟨C,hC,?_⟩
  intro R hR ρ V
  have hv (v) (hm : v ∈ V) :
      PrimitiveVector v ∧ R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ < 2*R := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
    exact ⟨(mem_primitiveVectors.mp h₁).1,h₂⟩
  refine ⟨fun s hs => (h R hR).1 s hs _ ?_,(h R hR).2 V hv⟩
  intro v hm
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hm
  exact ⟨(hv v h₁).1,(hv v h₁).2.1,(hv v h₁).2.2,h₂⟩

/-- Heights in §7. A uniformly chosen reducible matrix has a unique rational
eigenline with probability tending to one. The distribution of its normalized
logarithmic height has the same limit with or without conditioning. -/
theorem line_height_law {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    Tendsto (fun T => (uniqueLineCount n b T : ℝ) / reducibleCount n b T) atTop (𝓝 1) ∧
    ∀ x : ℝ,
      Tendsto (fun T => (shortUniqueCount n b T x : ℝ) / reducibleCount n b T)
        atTop (𝓝 (min 1 (max 0 (x/((n:ℝ)-1))))) ∧
      Tendsto (fun T => (shortUniqueCount n b T x : ℝ) / uniqueLineCount n b T)
        atTop (𝓝 (min 1 (max 0 (x/((n:ℝ)-1))))) :=
  ⟨unique_eigenline_proportion hn b, fun x =>
    ⟨line_height_distribution hn b x,conditional_line_height_distribution hn b x⟩⟩

end Matrices
