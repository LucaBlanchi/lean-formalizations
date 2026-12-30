module
public import Proofs.Raj.Triangle

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
open scoped Fin.NatCast
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {p : ℕ → ℕ} {i j : ℤ} {k : ℕ} {a : Shift → Fin k}
def HasLayout (μ : Measure PhaseShift) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ η : ℝ, 0 < η →
    ∃ Y : Fin k → Set PhaseShift,
      (∀ i, MeasurableSet (Y i) ∧ μ.real (Y i) = 1/(k:ℝ)) ∧
      Pairwise (Disjoint on Y) ∧ (⋃ i, Y i) = Set.univ ∧
      ∀ i j n, |μ.real (Y i ∩ timeShift n ⁻¹' Y j) -
        layout (diagonalWeight 1 k n) i j| ≤ η / ((k:ℝ)^2)

lemma ideal_lip (i j : Fin k) (s t : ℝ) :
    |ideal i j s - layout t i j| ≤ |s-t| := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := i.isLt; omega)
  let d := (if i = j then 1/(k:ℝ) else 0) - 1/(k:ℝ) * (1/k)
  have he : ideal i j s - layout t i j = (s-t)*d := by
    unfold ideal layout d
    split <;> ring
  rw [he,abs_mul]
  have h : (0:ℝ) ≤ 1/(k:ℝ) := by positivity
  have h' : (1:ℝ)/k ≤ 1 := (div_le_one (by linarith)).mpr hk
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  have e : (1:ℝ)/k * (1/k) ≤ 1/k := mul_le_of_le_one_right h h'
  have e' := mul_nonneg h h
  unfold d
  split <;> constructor <;> linarith

lemma partition (h : Law ρ μ) (hd : Fades ρ) (hm : StrongMix μ (invariant h)) :
    HasLayout μ := by
  intro k hk η hη
  have : NeZero k := ⟨hk.ne'⟩
  let δ := η / ((k:ℝ)^2) / 2
  have pos : 0 < δ := by unfold δ; positivity
  let D := (k:ℝ)^2 + k
  have dp : 0 < D := by unfold D;positivity
  obtain ⟨a,ha,he⟩ := marker h hd hm k (div_pos pos dp)
  have hb : μ.real (errAt a 1) ≤ δ / D := by simpa [errAt] using he
  obtain ⟨Y,⟨ma,dis,cov⟩,ht⟩ := uniform_pick h hd hk ha pos
  refine ⟨Y,ma,dis,cov,fun i j n => ?_⟩
  have e := (hit_bound (invariant h) ha hb n).trans
    (le_of_eq (show D*(δ/D) = δ by field_simp))
  refine (abs_sub_le _ (ideal i j (μ.real (hit a n))) _).trans ?_
  exact (add_le_add (ht i j n).le ((ideal_lip i j _ _).trans e)).trans
    (le_of_eq (add_halves _))

end SpectralMultiplicity.Raj
