module

public import Proofs

@[expose] public section
namespace AMC
open Filter Set Topology

/-- Stable defects are precisely the minima along repeated squaring orbits. -/
theorem stable_minima :
    (∀ n : ℕ, 1 < n → ∃ j : ℕ, Stable (n^(2^j)) ∧
      ∀ k : ℕ, defect (n^(2^j)) ≤ defect (n^(2^k))) ∧
    stableDefects = {x | ∃ n : ℕ, 1 < n ∧ IsLeast (range (fun k : ℕ => defect (n^(2^k)))) x} := by
  refine ⟨fun _ h => orbit_min h,?_⟩
  ext x
  constructor
  · rintro ⟨n,hn,hs,rfl⟩
    refine ⟨n,hn,⟨0,by simp⟩,?_⟩
    rintro _ ⟨k,rfl⟩
    simp only [defect,hs k,log_square hn,Nat.cast_add]
    linarith
  rintro ⟨n,hn,⟨k,rfl⟩,h⟩
  obtain ⟨j,hj,hmin⟩ := orbit_min hn
  exact ⟨_,big_square hn j,hj,le_antisymm (h ⟨j,rfl⟩) (hmin k)⟩

/-- Section 2, the deletion identity for the defects with nonnegative integral slack. -/
theorem deletion : derivedSet padded = (fun x : ℝ => x+1) '' padded := by
  exact deletion_result

/-- Theorem 1.1. The closure is a disjoint union of translates of the stable set. -/
theorem closure_identity :
    closure defects = closure stableDefects ∧
    closure defects = {x | ∃ d ∈ stableDefects, ∃ k : ℕ, x = d + k} ∧
    (∀ d ∈ stableDefects, ∀ e ∈ stableDefects, ∀ j k : ℕ, d+j = e+k → j = k) ∧
    derivedSet (closure defects) = (fun x : ℝ => x+1) '' closure defects := by
  exact ⟨closure_all.trans closure_padded.symm,closure_all.trans padded_stable,
    fun _ hd _ he _ _ h => stable_unique hd he h,by rw [closure_all,deletion_result]⟩

/-- Section 2. Appending sufficiently many squarings and adding one is optimal
and preserves stability. -/
theorem stable_extension (n : ℕ) (hn : 1 < n) (hs : Stable n) :
    ∀ᶠ k : ℕ in atTop, Stable (n^(2^k)+1) ∧ length (n^(2^k)+1) = length n+k+1 := by
  exact extension_result hs hn

/-- Theorem 1.1 for each of the three sets, strictly below a positive integer k. -/
theorem initial_segments (X : Set ℝ)
    (h : X = defects ∨ X = stableDefects ∨ X = closure defects)
    (k : ℕ) (hk : 0 < k) :
    Nonempty ((X ∩ Iio (k:ℝ) : Set ℝ) ≃o (Ordinal.omega0.{0}^k).ToType) := by
  rcases h with rfl|rfl|rfl
  · exact initial_result stable_subset defects_subset hk
  · exact initial_result (Subset.refl _) (stable_subset.trans defects_subset) hk
  · rw [closure_all]; exact initial_result (stable_subset.trans defects_subset) (Subset.refl _) hk

/-- Theorem 1.1. The three sets are well-ordered of type ω^ω. -/
theorem global_type (X : Set ℝ)
    (h : X = defects ∨ X = stableDefects ∨ X = closure defects) :
    Nonempty (X ≃o (Ordinal.omega0.{0}^Ordinal.omega0.{0}).ToType) := by
  rcases h with rfl|rfl|rfl
  · exact set_order _ stable_subset defects_subset
  · exact set_order _ (Subset.refl _) (stable_subset.trans defects_subset)
  · rw [closure_all]; exact set_order _ (stable_subset.trans defects_subset) (Subset.refl _)

/-- The minimum defining stable length is attained permanently. -/
theorem stable_length (n : ℕ) (hn : 1 < n) :
    ∀ᶠ j : ℕ in atTop, length (n^(2^j)) = stableLength n + j := by
  exact stable_eventually hn

/-- The quartic in the introduction, and the monic reciprocal of the quartic
in Section 5, have divergent overhead and bounded overhead after one squaring. -/
theorem quartic_separation (w : ℕ) (hw : w = 1 ∨ w = 2) :
    (∀ C : ℕ, ∀ᶠ t : ℕ in atTop, t+C < length (quartic w (tower t))) ∧
    (∃ C : ℕ, ∀ t : ℕ, length (quartic w (tower t)^2) ≤ t+C) := by
  refine ⟨quartic_diverges hw,?_⟩
  rcases hw with rfl|rfl
  · exact fast_square
  · exact fast_seven

/-- Unbounded savings even for squares with exactly seven binary ones. -/
theorem seven_ones (g : ℕ) :
    ∀ᶠ t : ℕ in atTop, (Nat.digits 2 (quartic 2 (tower t)^2)).sum = 7 ∧
      length (quartic 2 (tower t)^2) + g < length (quartic 2 (tower t)) := by
  exact seven_result g

/-- Theorem 1.3, the first assertion. -/
theorem persistent_gains (g : ℕ) :
    ∃ j > g, ∀ N : ℕ, ∃ n > N, 1 < n ∧ gain n = j := by
  exact gain_persistent g

/-- Theorem 1.4, qualitative divergence on the stated family. -/
theorem subtraction_gap (g : ℕ) :
    ∀ᶠ t : ℕ in atTop, tau (tower t - 1) + g < length (tower t - 1) := by
  exact subtraction_gap_result g

open Polynomial

/-- Theorem 1.2, the ordinary length dichotomy. -/
theorem polynomial_dichotomy (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    (∀ᶠ t : ℕ in atTop, 0 < p.eval (tower t : ℤ)) ∧
    ((∀ i, 0 ≤ p.coeff i) → ∃ B : ℕ, ∀ᶠ t : ℕ in atTop,
      length ((p.eval (tower t : ℤ)).toNat) = t+B) ∧
    ((∃ i, p.coeff i < 0) → ∀ B : ℕ, ∀ᶠ t : ℕ in atTop,
      t+B < length ((p.eval (tower t : ℤ)).toNat)) := by
  refine ⟨(poly_bounds hp hd).mono fun _ hb => hb.1,poly_permanent hp hd,?_⟩
  rintro ⟨i,hi⟩
  exact poly_diverges hp hd (fun h => hi.not_ge (h i))

/-- Section 5. The first bounded offset in a family can occur at any
specified positive squaring step. -/
theorem first_bounded_offset (J : ℕ) :
    ∃ p : ℤ[X], p.Monic ∧ 0 < p.natDegree ∧
      (∀ j ≤ J, ∀ B : ℕ, ∀ᶠ t : ℕ in atTop,
        t+B < length (((p.eval (tower t : ℤ)).toNat)^(2^j))) ∧
      (∃ B : ℕ, ∀ᶠ t : ℕ in atTop,
        length (((p.eval (tower t : ℤ)).toNat)^(2^(J+1))) = t+B) := by
  exact prescribed_drop J

/-- Theorem 1.3. The first stabilizing exponent is unbounded, even
requiring an arbitrarily large saving at the next step. -/
theorem unbounded_horizon (J g N : ℕ) :
    ∃ n > N, 1 < n ∧ length (n^(2^(J+1))) + g < length (n^(2^J)) ∧
      ∀ j ≤ J, stableLength n + j < length (n^(2^j)) := by
  exact horizon_result J g N

/-- Theorem 1.2 for each fixed finite horizon, including the first
attainment of its final offset. -/
theorem finite_horizon (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) (J : ℕ)
    (hc : ∀ i, 0 ≤ (p^(2^J)).coeff i) :
    ∃ B j : ℕ, j ≤ J ∧ (∀ i, 0 ≤ (p^(2^j)).coeff i) ∧ ∀ᶠ t : ℕ in atTop,
      let a := (p.eval (tower t : ℤ)).toNat
      length (a^(2^J)) = t+B+J ∧ length (a^(2^j)) = t+B+j ∧
        ∀ k < j, t+B+k < length (a^(2^k)) := by
  exact Simulation.polynomial_horizon hp hd hc

/-- Theorem 1.2. When some dyadic power is coefficientwise nonnegative,
every sufficiently late stabilizing index is at least the first such power index. -/
theorem stabilizing_index (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    (J : ℕ) (hc : ∀ i, 0 ≤ (p^(2^J)).coeff i) :
    ∀ᶠ t : ℕ in atTop, ∀ k : ℕ,
      let a := (p.eval (tower t : ℤ)).toNat
      stableLength a + k = length (a^(2^k)) → ∀ i, 0 ≤ (p^(2^k)).coeff i := by
  exact Simulation.eventual_positive hp hd hc

/-- Section 8. Uniform separation below towers even for stable length.
The positive constant here is existential. -/
theorem stable_separation (m C : ℕ) (hm : 1 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t n : ℕ, 1 < n → stableLength n ≤ t+C → n < m^(2^t) →
      Real.logb 2 n / 2^t ≤ Real.logb 2 m - ε := by
  exact Simulation.forbidden hm C

/-- Theorem 1.2, stable divergence whenever the values lie below the leading term. -/
theorem below_leading (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    (hs : ∀ᶠ t : ℕ in atTop, p.eval (tower t : ℤ) < (tower t : ℤ)^p.natDegree)
    (B : ℕ) : ∀ᶠ t : ℕ in atTop, t+B < stableLength ((p.eval (tower t : ℤ)).toNat) := by
  have hm : 1 < (2:ℕ)^p.natDegree := one_lt_pow₀ (by decide) hd.ne'
  filter_upwards [Simulation.stable_close hm B,poly_bounds hp hd,hs] with t ht hu hv
  rw [←pow_mul,mul_comm,pow_mul] at ht
  apply ht _ hu.2.1
  unfold input tower
  zify
  have hpv := hu.1
  unfold tower at hpv
  push_cast at hpv
  rw [Int.toNat_of_nonneg hpv.le]
  unfold tower at hv
  push_cast at hv
  exact hv

/-- The pointwise strict inequality implying G₁(X) < G(X). -/
theorem strict_gain (n : ℕ) (hn : 1 < n) :
    (length n : ℤ) - length (n^2) < gain n := by
  have h : stableLength n + 1 ≤ length (n^2) := Simulation.cost_mono hn 1
  unfold gain
  omega

/-- A pointwise form of the upper bound in Theorem 1.3, even for
the ordinary length in place of the saving. -/
theorem uniform_upper (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 2 ≤ n → n ≤ X →
      (length n : ℝ) * Real.logb 2 (Real.logb 2 X) ≤ (1+ε) * Real.logb 2 X := by
  filter_upwards [Simulation.upper ε he] with X h n _ hn
  exact h n hn

/-- Theorem 1.4, linear simulation for bounded excess over log log. -/
theorem bounded_simulation (D : ℝ) :
    ∃ C : ℕ, ∀ n : ℕ, 1 < n → (tau n : ℝ) - Real.logb 2 (Real.logb 2 n) ≤ D →
      length n ≤ 3*tau n+C := by
  exact Simulation.signed_linear D

/-- Section 7. A single program may realize the nonzero magnitudes of
any fixed number of selected intermediate registers within the same slope. -/
theorem selected_outputs (D : ℝ) (k : ℕ) :
    ∃ C : ℕ, ∀ (a : ℕ → ℤ) (t : ℕ), a 0 = 1 →
      (∀ i < t, ∃ j ≤ i, ∃ l ≤ i, a (i+1) = a j + a l ∨
        a (i+1) = a j * a l ∨ a (i+1) = a j - a l) →
      1 < (a t).natAbs → (t : ℝ) - Real.logb 2 (Real.logb 2 (a t).natAbs) ≤ D →
      ∀ p : Fin k → ℕ, (∀ j, p j ≤ t) → ∃ s ≤ 3*t+C, ∃ b, Chain b s ∧
        ∀ j, a (p j) = 0 ∨ ∃ l ≤ s, b l = (a (p j)).natAbs := by
  obtain ⟨f,h⟩ := Simulation.enough D
  obtain ⟨C,hC⟩ := Simulation.finite_outputs f k
  refine ⟨C,?_⟩
  intro a t ha hstep hn hd
  have hx : Simulation.Program a t := ⟨ha,hstep⟩
  exact hC hx (h hx hn hd)

/-- Section 7. The absolute value of any fixed integer polynomial at
the tower costs at most three operations per squaring plus a constant. -/
theorem polynomial_upper (p : ℤ[X]) :
    ∃ C : ℕ, ∀ t : ℕ, length ((p.eval (tower t : ℤ)).natAbs) ≤ 3*t+C := by
  exact Simulation.polynomial_cost p

/-- Section 7, a single subtraction, with an explicit constant. -/
theorem single_subtraction (U V : ℕ) (h : V < U) (hp : 0 < V) :
    length (U-V) ≤ (length U+1)*(6*Nat.log 2 V+12) := by
  exact Simulation.single h hp

/-- Theorem 1.3, quantitative lower bound, even among squares with seven ones. -/
theorem one_step_rate :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, 1 < n ∧ (n:ℝ) ≤ x ∧
      (Nat.digits 2 (n^2)).sum = 7 ∧
      (length (n^2):ℝ) + (Cost.log3 x / Real.logb 2 (Cost.log3 x)) / 16384 ≤ length n := by
  exact Cost.maximum_lower

/-- Section 4, quantitative monic lower bound on almost all tower heights.
The set of exceptions on [X,2X] has size at most √X. -/
theorem typical_monic_rate (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    (neg : ¬ ∀ i, 0 ≤ p.coeff i) (E : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc X (2*X) →
      (∀ t ∈ S, (length (p.eval (tower t:ℤ)).toNat:ℝ) ≤ t + (E:ℝ) + Cost.saving t) →
      S.card^2 ≤ X := by
  exact Cost.typical hp hd neg E

/-- Theorem 1.4, lower rate on all but at most √X heights in [X,2X]. -/
theorem typical_subtraction_rate :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc X (2*X) →
      (∀ t ∈ S, (length (tower t-1):ℝ) ≤ tau (tower t-1) + Cost.saving t) → S.card^2 ≤ X := by
  exact Cost.subtraction_typical

/-- Theorem 1.4, simulation with explicit absolute constants. -/
theorem effective_simulation (n : ℕ) (hn : 1 < n) :
    (length n : ℝ) ≤ 3*tau n +
      (2:ℝ)^((2:ℝ)^(164*((tau n:ℝ)-Real.logb 2 (Real.logb 2 n))) : ℝ) := by
  exact Effective.effective_signed hn

/-- Section 4. At any fixed excess, testing the stable bound requires
only a fixed number of squarings, independent of the tower height. -/
theorem bounded_horizon (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) (C : ℕ) :
    ∃ J : ℕ, ∀ᶠ t : ℕ in atTop,
      let a := (p.eval (tower t : ℤ)).toNat
      stableLength a ≤ t+C ↔ length (a^(2^J)) ≤ t+C+J := by
  exact Stabilize.horizon hp hd C

/-- Theorem 1.2. The stable dichotomy and the eventual value of the
first minimizing index. Nonnegativity at that index gives j ≥ ν(p). -/
theorem stable_dichotomy (p : ℤ[X]) (hp : p.Monic) (hd : 0 < p.natDegree) :
    (∀ᶠ t : ℕ in atTop, 0 < p.eval (tower t : ℤ)) ∧
    ((∃ i : ℕ, ∀ k, 0 ≤ (p^(2^i)).coeff k) →
      ∃ B j : ℕ, (∀ k, 0 ≤ (p^(2^j)).coeff k) ∧ ∀ᶠ t : ℕ in atTop,
        let a := (p.eval (tower t : ℤ)).toNat
        stableLength a = t+B ∧ length (a^(2^j)) = t+B+j ∧
          ∀ k < j, t+B+k < length (a^(2^k))) ∧
    ((¬ ∃ i : ℕ, ∀ k, 0 ≤ (p^(2^i)).coeff k) →
      ∀ B : ℕ, ∀ᶠ t : ℕ in atTop, t+B < stableLength ((p.eval (tower t : ℤ)).toNat)) := by
  exact ⟨(poly_bounds hp hd).mono fun _ hb => hb.1,Stabilize.permanent hp hd,
    Stabilize.diverges hp hd⟩

end AMC
