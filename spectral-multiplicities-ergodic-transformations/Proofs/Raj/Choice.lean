module
public import Proofs.Raj.Decay
public import Proofs.Raj.SmallBall

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {N : ℕ} {e : ℝ}

variable {C δ : ℝ} {k : ℕ}

lemma sample_good (hC : μ ≤ ENNReal.ofReal C • haar) (h : 0 < C) (hδ : 0 < δ)
    (a : Fin k → ℤ) (i : Fin k) (ha : a i ≠ 0) (t : Torus)
    (hN : 0 < N) (he : 0 < e) (m : ℕ)
    (h1 : (N:ℝ)^k * (C*(2*δ)) < 1/2)
    (h2 : (2 * (N:ℝ)^m + 1) * (4 * Real.exp (-(e^2/2)*N)) < 1/2)
    {P : Torus → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∃ s : Fin N → Torus, (∀ l, P (s l)) ∧ s ∉ bad μ N m e ∧
      ∀ j : Fin k → Fin N, Injective j → δ < dist (combo a (s ∘ j)) t := by
  let B := {s | ∃ j : Fin k → Fin N, Injective j ∧ dist (combo a (s ∘ j)) t ≤ δ}
  have hB : (iid μ N).real (B ∪ bad μ N m e) < 1 := by
    apply (measureReal_union_le _ _).trans_lt
    conv_rhs => rw [show (1:ℝ) = 1/2 + 1/2 by norm_num]
    exact add_lt_add ((random_avoid hC h hδ a i ha t).trans_lt h1)
      ((bad_le m hN he).trans_lt h2)
  by_contra! hne
  have full : ∀ᵐ s ∂iid μ N, s ∈ B ∪ bad μ N m e := by
    have H : ∀ᵐ s ∂iid μ N, ∀ l, P (s l) := by
      exact ae_all_iff.mpr (fun l =>
        (measurePreserving_eval (fun _ : Fin N => μ) l).quasiMeasurePreserving.ae hp)
    filter_upwards [H] with s hs
    by_cases hbad : s ∈ bad μ N m e
    · exact Or.inr hbad
    exact Or.inl (hne s hs hbad)
  rw [Measure.real,measure_congr (ae_eq_univ.mpr (ae_iff.mp full)),measure_univ,ENNReal.toReal_one] at hB
  exact lt_irrefl _ hB

end SpectralMultiplicity.Raj
