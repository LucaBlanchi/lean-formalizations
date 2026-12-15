module

public import Matrices.RationalHeightBound
public import Matrices.SectionFull

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- A determinant charge for changing a short real basis into integral columns.
The integral columns need not generate the full lattice. -/
theorem covolume_le_det_mul_prod_norm (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis (Fin k) ℝ E)
    (B : Matrix (Fin k) (Fin k) ℝ) (hd : B.det ≠ 0)
    (hm : ∀ j, (∑ i, B i j • b i) ∈ L) :
    ZLattice.covolume L ≤ |B.det| * ∏ i, ‖b i‖ := by
  have hn : LinearMap.det (B.toLin b b) ≠ 0 := by simpa using hd
  let e := (B.toLin b b).equivOfDetNeZero hn
  let c := b.map e
  have hc (j) : c j = ∑ i, B i j • b i := by
    rw [show c j = e (b j) from Basis.map_apply _ _ _]
    exact Matrix.toLin_self b b B j
  have hcb : b.toMatrix c = B := by
    ext i j
    rw [Basis.toMatrix_apply, hc]
    exact congrFun (b.repr_sum_self (fun i => B i j)) i
  have hl : span ℤ (Set.range c) ≤ L := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [hc]
    exact hm j
  have he : ZLattice.covolume (span ℤ (Set.range c)) =
      |B.det| * ZLattice.covolume (span ℤ (Set.range b)) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
          (ZSpan.isAddFundamentalDomain c volume),
        ZLattice.covolume_eq_measure_fundamentalDomain _ volume
          (ZSpan.isAddFundamentalDomain b volume), ZSpan.measureReal_fundamentalDomain c volume b,
        Basis.det_apply, hcb]
  refine (covolume_antitone hl).trans (he.trans_le ?_)
  exact mul_le_mul_of_nonneg_left (covolume_le_prod_norm _ b.linearIndependent
    ((finrank_eq_card_basis b).trans (Fintype.card_fin k))
    (fun i => subset_span (Set.mem_range_self i))) (abs_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem section_isZLattice_of_det_columns {v : Fin k → E} (hv : LinearIndependent ℝ v)
    (L : Submodule ℤ E) (B : Matrix (Fin k) (Fin k) ℝ) (hd : B.det ≠ 0)
    (hm : ∀ j, (∑ i, B i j • v i) ∈ L)
    [DiscreteTopology (L.comap ((span ℝ (Set.range v)).subtype.restrictScalars ℤ))] :
    IsZLattice ℝ (L.comap ((span ℝ (Set.range v)).subtype.restrictScalars ℤ)) := by
  let b := Basis.span hv
  have hn : LinearMap.det (B.toLin b b) ≠ 0 := by simpa using hd
  let e := (B.toLin b b).equivOfDetNeZero hn
  let c := b.map e
  constructor
  apply top_unique
  rw [← c.span_eq]
  apply span_mono
  rintro _ ⟨j,rfl⟩
  have hc : c j = ∑ i, B i j • b i := by
    rw [show c j = e (b j) from Basis.map_apply _ _ _]
    exact Matrix.toLin_self b b B j
  rw [hc]
  change ((∑ i, B i j • Basis.span hv i : span ℝ (Set.range v)) : E) ∈ L
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Basis.span_apply] using hm j

theorem section_covolume_le_det_mul_prod_norm {v : Fin k → E} (hv : LinearIndependent ℝ v)
    (L : Submodule ℤ E) (B : Matrix (Fin k) (Fin k) ℝ) (hd : B.det ≠ 0)
    (hm : ∀ j, (∑ i, B i j • v i) ∈ L)
    [DiscreteTopology L] :
    ZLattice.covolume (L.comap ((span ℝ (Set.range v)).subtype.restrictScalars ℤ))
      ≤ |B.det| * ∏ i, ‖v i‖ := by
  have := section_discrete L (span ℝ (Set.range v))
  have := section_isZLattice_of_det_columns hv L B hd hm
  have he (i) : ‖Basis.span hv i‖ = ‖v i‖ := by rw [Basis.span_apply]; rfl
  simp_rw [← he]
  apply covolume_le_det_mul_prod_norm _ (Basis.span hv) B hd
  intro j
  change ((∑ i, B i j • Basis.span hv i : span ℝ (Set.range v)) : E) ∈ L
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Basis.span_apply] using hm j

end Matrices
