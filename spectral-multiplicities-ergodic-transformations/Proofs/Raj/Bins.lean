module
public import Proofs.Raj.Moving

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {p : ℕ → ℕ} {i j : ℤ} {k : ℕ} {a : Shift → Fin k}

variable {b : ℝ} {ν' : ProbabilityMeasure PairSpace} {n : ℕ → ℤ}

lemma diff_rect (π : Measure PairSpace) [IsFiniteMeasure π] {σ : Measure Circle}
    [IsProbabilityMeasure σ] (c : Cuts σ k) (i j : Fin k) :
    π.real (c.bin i ×ˢ c.bin j) =
      (π.real (below (c.t (i.val+1)) ×ˢ below (c.t (j.val+1))) -
       π.real (below (c.t i.val) ×ˢ below (c.t (j.val+1)))) -
      (π.real (below (c.t (i.val+1)) ×ˢ below (c.t j.val)) -
       π.real (below (c.t i.val) ×ˢ below (c.t j.val))) := by
  have E (t : ℝ) :
      π.real (c.bin i ×ˢ below t) =
       π.real (below (c.t (i.val+1)) ×ˢ below t) - π.real (below (c.t i.val) ×ˢ below t) := by
    rw [← measureReal_sdiff (Set.prod_mono (c.mono (Nat.le_succ _) i.isLt) Set.Subset.rfl)
      ((below_meas _).prod (below_meas _))]
    congr 1;ext; simp [Cuts.bin];tauto
  rw [← E,← E,← measureReal_sdiff (Set.prod_mono Set.Subset.rfl (c.mono (Nat.le_succ _) j.isLt))
    ((c.measurable i).prod (below_meas _))]
  congr 1;ext; simp [Cuts.bin];tauto

def ideal (i j : Fin k) (b : ℝ) :=
  b * (if i = j then 1/(k:ℝ) else 0) + (1-b) * (1/k * (1/k))

lemma bins_limit (mp : ∀ l, MeasurePreserving (rotate l) μ μ)
    (ha : ∀ i, MeasurableSet {x | a x = i})
    (hb : b ∈ Set.Icc (0:ℝ) 1) (he : (ν':Measure PairSpace) = law2 b)
    (ht : Tendsto (fun m => pairLaw μ ha (p m) (n m)) atTop (𝓝 ν'))
    (v : ∀ m, Cuts (μ.map (pick a (p m))) k)
    (i j : Fin k) :
    Tendsto (fun m => (pairLaw μ ha (p m) (n m) : Measure PairSpace).real
      ((v m).bin i ×ˢ (v m).bin j)) atTop (𝓝 (ideal i j b)) := by
  obtain ⟨c⟩ := cuts uniform (show 0 < k from Nat.pos_of_ne_zero (by have := i.isLt;omega))
  have meas (m : ℕ) : IsProbabilityMeasure (μ.map (pick a (p m))) :=
    (Measure.isProbabilityMeasure_map_iff (pick_meas ha _).aemeasurable).mpr inferInstance
  have lim {r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) :
      Tendsto (fun m => (pairLaw μ ha (p m) (n m) : Measure PairSpace).real
        (below ((v m).t r) ×ˢ below ((v m).t s))) atTop
        (𝓝 ((ν':Measure PairSpace).real (below (c.t r) ×ˢ below (c.t s)))) := by
    rw [he,mass_law hb _ _ (below_meas _) (below_meas _)]
    exact (moving mp ha hb he ht c v hr hs).congr fun m =>
      (pair_box μ ha _ _ _ _ (below_meas _) (below_meas _)).symm
  have val : (ν':Measure PairSpace).real (c.bin i ×ˢ c.bin j) = ideal i j b := by
    rw [he,mass_law hb _ _ (c.measurable _) (c.measurable _),c.size,c.size,ideal]
    by_cases h : i = j
    · simp [h,c.size]
    · simp [Set.disjoint_iff_inter_eq_empty.mp (c.disj h),h]
  rw [← val,diff_rect]
  simp_rw [diff_rect _ (v _)]
  exact ((lim i.isLt j.isLt).sub (lim i.isLt.le j.isLt)).sub
    ((lim i.isLt j.isLt.le).sub (lim i.isLt.le j.isLt.le))

end SpectralMultiplicity.Raj
