module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Matrices.ScaledCell
public import Mathlib.Data.Set.Card

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (x : E) {q : ℝ} {K : Set E}

theorem cosetRegion_finite (hq : 0 < q) (hk : Bornology.IsBounded K) :
    (cosetRegion L x q K).Finite := by
  obtain ⟨R,hR⟩ := hk.subset_closedBall x
  have hf : (closedBall (0:E) (R/q) ∩ (L : Set E)).Finite := by
    change ((_ : Set E) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  apply (hf.image (fun z => x + q • z)).subset
  rintro _ ⟨hy,z,hz,rfl⟩
  refine ⟨z,⟨?_,hz⟩,rfl⟩
  have he := hR hy
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hq] at he
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ hq, mul_comm]
  exact he

variable [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Count a single congruence class in a bounded region. The inner and outer
sets need only meet the stated metric containment conditions. -/
theorem cosetRegion_sandwich (hq : 0 < q) (hk : Bornology.IsBounded K)
    {I O : Set E} (ho : Bornology.IsBounded O)
    (hi : ∀ z ∈ I, ∀ y, ‖z-y‖ ≤ q * latticeCellRadius L → y ∈ K)
    (hu : ∀ y ∈ K, ∀ z, ‖z-y‖ ≤ q * latticeCellRadius L → z ∈ O) :
    μ.real I ≤ (cosetRegion L x q K).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ∧
    (cosetRegion L x q K).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) ≤ μ.real O := by
  classical
  obtain ⟨S,hm,hs,hb⟩ := exists_cell_radius L
  have hf := cosetRegion_finite L x hq hk
  let F := hf.toFinset
  let U := ⋃ y ∈ F, scaledCell S q y
  have hF (y : E) : y ∈ F ↔ y ∈ cosetRegion L x q K := hf.mem_toFinset
  have hU : U ⊆ O := by
    intro z hz
    obtain ⟨y,hy,hzy⟩ := Set.mem_iUnion₂.mp hz
    exact hu y ((hF y).mp hy).1 z (scaledCell_norm hb hq hzy)
  have hlo : I ⊆ U := by
    intro z hz
    obtain ⟨a,ha,_⟩ := scaledCell_coset hs x hq z
    exact Set.mem_iUnion₂.mpr ⟨_,(hF _).mpr ⟨hi _ hz _ (scaledCell_norm hb hq ha),a,a.property,rfl⟩,ha⟩
  have hdis : (↑F : Set E).PairwiseDisjoint (scaledCell S q) := by
    rw [show (↑F : Set E) = cosetRegion L x q K from Set.ext hF]
    exact scaledCell_pairwise hs x hq K
  have := FiniteDimensional.proper ℝ E
  have hv : μ.real U = (cosetRegion L x q K).ncard * (q ^ finrank ℝ E * ZLattice.covolume L μ) := by
    have hfin : μ S ≠ ⊤ := (Metric.isBounded_closedBall.subset
      (show S ⊆ closedBall 0 (latticeCellRadius L) by
        intro y hy; rw [mem_closedBall, dist_zero_right]; exact hb _ hy)).measure_lt_top.ne
    unfold U
    rw [measureReal_biUnion_finset hdis (fun y _ => scaledCell_measurable hm hq y)
        (fun y _ => by rw [scaledCell_measure μ hq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
      ZLattice.covolume_eq_measure_fundamentalDomain L μ (exactCell_fundamental hs hm μ),
      Set.ncard_eq_toFinset_card _ hf]
    simp only [measureReal_def, scaledCell_measure μ hq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hq.le _), Finset.sum_const, nsmul_eq_mul, F]
  rw [← hv]
  exact ⟨measureReal_mono hlo ((ho.subset hU).measure_lt_top.ne),
    measureReal_mono hU ho.measure_lt_top.ne⟩

end Matrices
