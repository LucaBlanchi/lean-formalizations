module

public import Matrices.RiemannCell
public import Matrices.BinaryPairs
public import Matrices.ProjectedHeight

@[expose] public section


namespace Matrices
open MeasureTheory Submodule Filter Module Real
open scoped Topology ENNReal
noncomputable section

variable {E : Type*} [AddCommGroup E] {Γ : AddSubgroup E} {s : Set E}

theorem ExactCell.square (h : ExactCell Γ s) : ExactCell (Γ.prod Γ) (s ×ˢ s) := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha,ha'⟩ := h x
  obtain ⟨b,hb,hb'⟩ := h y
  refine ⟨⟨(a.val,b.val),a.property,b.property⟩,⟨ha,hb⟩,?_⟩
  rintro ⟨⟨u,v⟩,hu,hv⟩ ⟨hx,hy⟩
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (ha' ⟨u,hu⟩ hx))
    (congrArg Subtype.val (hb' ⟨v,hv⟩ hy)))

variable {n : ℕ}

theorem pair_riemann_sum (w : PlanePair n → ℝ)
    (hw : ∀ᵐ x ∂volume, ContinuousAt w x)
    {C M : ℝ} (hc : 0 ≤ C) (hwc : ∀ x, |w x| ≤ C)
    (hwm : ∀ x, w x ≠ 0 → ‖x‖ ≤ M)
    (S : ℝ → Finset (PlanePair n))
    (hi : ∀ R ≥ 1, ∀ z ∈ S R, z.1 ∈ euclideanIntegerLattice n ∧ z.2 ∈ euclideanIntegerLattice n)
    (hz : ∀ R ≥ 1, ∀ z : PlanePair n, z.1 ∈ euclideanIntegerLattice n →
      z.2 ∈ euclideanIntegerLattice n → w ((√R)⁻¹ • z) ≠ 0 → z ∈ S R) :
    Tendsto (fun X : ℝ => (∑ z ∈ S X, w ((√X)⁻¹ • z)) / X^n)
      atTop (𝓝 (∫ x, w x)) := by
  let L := euclideanIntegerLattice n
  obtain ⟨s,hm,hs,hb⟩ := full_bounded_cell L IsZLattice.span_top
  have hc' : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have he : volume s = 1 := by
    have hh := ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (exactCell_fundamental hs hm volume)
    unfold L at hh
    rw [euclideanIntegerLattice_covolume,measureReal_def] at hh
    exact (ENNReal.ofReal_toReal hb.measure_lt_top.ne).symm.trans (by rw [← hh,ENNReal.ofReal_one])
  have hv : volume (s ×ˢ s) = 1 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,he,one_mul]
  have : (volume : Measure (PlanePair n)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have h := hs.square.riemann_sum (hm.prod hm) hv (hb.prod hb) w hw hc hwc hwm
    (fun R => S (R^2)) (fun R hr => hi _ (one_le_pow₀ hr)) (by
      intro R hr z hi' hne
      apply hz _ (one_le_pow₀ hr) z hi'.1 hi'.2
      rwa [sqrt_sq (zero_le_one.trans hr)])
  have ht := h.comp Real.tendsto_sqrt_atTop
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
  simp only [Function.comp_apply,PlanePair,finrank_prod,finrank_euclideanSpace_fin,
    ← two_mul, pow_mul,sq_sqrt hx]

end
end Matrices
