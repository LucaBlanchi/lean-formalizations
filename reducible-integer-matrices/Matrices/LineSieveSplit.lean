module

public import Matrices.LineShellCount
public import Matrices.ShellEnvelope

@[expose] public section


namespace Matrices
open Matrix Module Submodule MeasureTheory Metric Real Finset
noncomputable section

def lineThreshold (n : ℕ) :=
  max 1 (max (16 * log (2 * (tuplePrimeThreshold (lineSizes n) : ℝ))) (4 * log (lineCellFactor n)))

theorem lineThreshold_le {n : ℕ} {S : ℝ} (hS : 0 < S) (h : lineThreshold n ≤ log S) :
    16 * log (2 * (tuplePrimeThreshold (lineSizes n) : ℝ)) ≤ log S ∧
      lineCellFactor n ≤ S ^ ((1:ℝ)/4) := by
  obtain ⟨_,h'⟩ := max_le_iff.mp h
  obtain ⟨hl,hh⟩ := max_le_iff.mp h'
  refine ⟨hl,?_⟩
  rcases (lineCellFactor_nonneg n).eq_or_lt with he|hp
  · rw [← he]; positivity
  apply (Real.log_le_log_iff hp (by positivity)).mp
  rw [Real.log_rpow hS]
  linarith

theorem bad_line_shell_split {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S T ρ R : ℝ}, 0 < S → 0 ≤ ρ → 1 ≤ R → ρ*S ≤ T →
      lineThreshold n ≤ log S →
      ∀ V : Finset (Fin n → ℤ),
      (∀ v ∈ V, PrimitiveVector v) →
      (∀ v ∈ V, R ≤ ‖euclideanIntVector v‖ ∧ ‖euclideanIntVector v‖ ≤ 2*R) →
      (∀ v ∈ V, orthogonalLastMinimum v ≤ C*T) →
      ∀ s : (Fin n → ℤ) → Set (Matrix (Fin n) (Fin n) ℤ),
      (∀ v ∈ V, ∀ A ∈ s v, ∃ k : ℤ,A *ᵥ v = k • v) →
      (∀ v ∈ V, ∀ A ∈ s v, frob (A.map (Int.castRingHom ℝ)) ≤ T) →
      (∀ v ∈ V, ∀ A ∈ s v, ¬ FullLineGalois n (A.map (Int.castRingHom ℚ)).charpoly) →
      (∑ v ∈ V, ((s v).ncard : ℝ)) ≤
        5^n * lineSieveCost n * T^(n^2-n+1) * exp (-c * sqrt (log S)) +
        lineMatrixCost n C * T^(n^2-n+1) *
          ((V.filter (fun v => ρ * sqrt S < orthogonalLastMinimum v)).card / R^n : ℝ) := by
  obtain ⟨c,hc,h⟩ := bad_line_shell hn
  refine ⟨c,hc,fun {S T ρ R} hS hρ hR ht hl V hv hV hM s hs hb ha => ?_⟩
  let p := fun v : Fin n → ℤ => ρ * sqrt S < orthogonalLastMinimum v
  obtain ⟨hl',hu⟩ := lineThreshold_le hS hl
  have hp := h hS hρ hR ht hl' hu (V.filter (fun v => ¬ p v))
    (fun v hv' => hv v (mem_filter.mp hv').1)
    (fun v hv' => hV v (mem_filter.mp hv').1)
    (fun _ hv' => le_of_not_gt (mem_filter.mp hv').2)
    s (fun v hv' => hs v (mem_filter.mp hv').1)
    (fun v hv' => hb v (mem_filter.mp hv').1)
    (fun v hv' => ha v (mem_filter.mp hv').1)
  have hR' := zero_lt_one.trans_le hR
  have ht' := (mul_nonneg hρ hS.le).trans ht
  have hq := line_shell_count hn hC ht' hR' (V.filter p)
    (Y := ((V.filter p).card:ℝ)/R^n) (by rw [mul_div_cancel₀ _ (pow_pos hR' n).ne'])
    (fun v hv' => hv v (mem_filter.mp hv').1)
    (fun v hv' => (hV v (mem_filter.mp hv').1).1)
    (fun v hv' => hM v (mem_filter.mp hv').1)
    s (fun v hv' => hs v (mem_filter.mp hv').1)
    (fun v hv' => hb v (mem_filter.mp hv').1)
  rw [← Finset.sum_filter_add_sum_filter_not V p,add_comm]
  exact add_le_add hp hq

end
end Matrices
