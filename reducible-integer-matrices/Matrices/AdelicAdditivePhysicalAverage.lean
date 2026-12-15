module

public import Matrices.AdelicAdditivePhysicalEdge

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix Filter
open scoped ENNReal
noncomputable section

theorem physical_average_eventually (N D : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ {r : ℕ}, 0 < r → ∀ (K : Fin r → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (m : Fin r → ℕ),
    (∀ i, 0 < m i) → (∀ i, m i ≤ N) → (∀ i, Module.finrank ℚ (K i) ≤ N) →
    (∀ i, 2^(Module.finrank ℚ (K i)+1)*adelicSqrtDiscr (K i) ≤
      ENNReal.ofReal (T^(squareBudget N D B))) →
    ∀ F : ∀ i j, AdelicGL (K i) (m i) → AdelicGL (K j) (m j) → ℝ≥0∞,
    (∀ i j : Fin r, j.val = i.val+1 → PhysicalEdge N D B T (K i) (m i)
      (chainBand (K j) (m j) B T) (F i j)) →
    ∫⁻ x in Set.univ.pi (fun i => chainBand (K i) (m i) B T),
        adjacentProduct (fun i j => F i j (x i) (x j))
        ∂Measure.pi (fun i => canonicalAdelicHaar (K i) (m i)) ≤
      chainFactor N (squareBudget N D B) B T ^ r * ∏ i, adelicSqrtDiscr (K i) ^ (m i ^ 2) := by
  filter_upwards [chain_terminal.{0} (squareBudget_pos N D B) hB,physical_edge_bound N D hB]
    with T ht he
  intro r hr
  cases r with
  | zero => omega
  | succ r =>
    intro K _ _ m hp hm hk hd F hf
    exact chain_average K m (squareBudget N D B) B T
      (fun i : Fin r => F i.castSucc i.succ)
      (fun i => (hf i.castSucc i.succ rfl).measurable)
      (fun i => he _ (hp _) (hm _) (hk _) (hd _) (hf i.castSucc i.succ rfl))
      (ht _ (hp _) (hm _) (hk _) (hd _))

end
end Matrices.Prescribed
