module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace AiMath.Quantum

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Overlap with the actual constant unit vector lies in [0,1]. -/
theorem constant_unit_overlap_bounds (u : ι → ℝ) (c : ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hc0 : 0 ≤ c)
    (hu : ∑ i, (u i)^2 = 1) (hc : ∑ _ : ι, c^2 = 1) :
    0 ≤ (∑ i, u i*c) ∧ (∑ i, u i*c) ≤ 1 := by
  have ha0 : 0 ≤ ∑ i, u i*c := Finset.sum_nonneg fun i _ => mul_nonneg (hu0 i) hc0
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u (fun _ => c)
  rw [hu, hc] at hs
  constructor
  · exact ha0
  · nlinarith

/-- Exact Euclidean distance from the constant unit vector. -/
theorem constant_unit_distance_square (u : ι → ℝ) (c : ℝ)
    (hu : ∑ i, (u i)^2 = 1) (hc : ∑ _ : ι, c^2 = 1) :
    (∑ i, (u i-c)^2) = 2-2*(∑ i, u i*c) := by
  have heq : (∑ i, (u i-c)^2) =
      (∑ i, (u i)^2) - 2*(∑ i, u i*c) + ∑ _ : ι, c^2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq, hu, hc]
  ring

/-- Quantitative proximity to uniform weights from the actual quadratic
spectral-gap bound. The gap hypothesis is kept explicit for the Fourier
convolution block to discharge; the bias bound comes from any actual POVM.
No existence of optimal weights is assumed. -/
theorem weight_closeness_from_spectral_gap
    (K : Matrix ι ι ℝ) (u : ι → ℝ) (c e γ ρ : ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hc0 : 0 ≤ c)
    (hu : ∑ i, (u i)^2 = 1) (hc : ∑ _ : ι, c^2 = 1)
    (hγ0 : 0 ≤ γ) (hρ : ρ ≤ 1/2) (he : e ≤ γ)
    (hbias : (1-2*e)^2 ≤ ∑ i, ∑ j, u i * K i j * u j)
    (hgap : (∑ i, ∑ j, u i * K i j * u j) ≤
      (1-γ)*(∑ i, u i*c)^2 + ρ*(1-(1-γ)*(∑ i, u i*c)^2)) :
    (∑ i, (u i-c)^2) ≤ 16*γ := by
  let a := ∑ i, u i*c
  let Q := ∑ i, ∑ j, u i*K i j*u j
  have ha := constant_unit_overlap_bounds u c hu0 hc0 hu hc
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 := ha.2
  have ha2 : a^2 ≤ 1 := by nlinarith
  have hweak : Q ≤ a^2 + ρ*(1-a^2) := by
    have hg : Q ≤ (1-γ)*a^2 + ρ*(1-(1-γ)*a^2) := hgap
    have hn := mul_nonneg (mul_nonneg hγ0 (sq_nonneg a))
      (by linarith : 0 ≤ 1-ρ)
    nlinarith
  have hupper : Q ≤ (1+a^2)/2 := by
    have hn := mul_nonneg (by linarith : 0 ≤ 1/2-ρ) (sub_nonneg.mpr ha2)
    nlinarith
  have hlower : 1-4*γ ≤ Q := by
    have hb : (1-2*e)^2 ≤ Q := hbias
    nlinarith [sq_nonneg e]
  have hlin := mul_nonneg ha0 (sub_nonneg.mpr ha1)
  have hdist := constant_unit_distance_square u c hu hc
  change (∑ i, (u i-c)^2) = 2-2*a at hdist
  nlinarith

#print axioms weight_closeness_from_spectral_gap

end AiMath.Quantum
