module

public import Matrices.RationalHeight
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem covolume_antitone {L M : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology M] [IsZLattice ℝ M] (h : L ≤ M) :
    ZLattice.covolume M ≤ ZLattice.covolume L := by
  have he := ZLattice.covolume_div_covolume_eq_relIndex' L M h
  have hm := ZLattice.covolume_pos M volume
  have hp := div_pos (ZLattice.covolume_pos L volume) hm
  rw [he, Nat.cast_pos] at hp
  rw [← one_le_div hm, he]
  exact_mod_cast (show 1 ≤ L.toAddSubgroup.relIndex M.toAddSubgroup from hp)

/-- Hadamard's inequality for the covolume of a lattice containing a basis. -/
theorem covolume_le_prod_norm {k : ℕ} (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {v : Fin k → E} (hv : LinearIndependent ℝ v)
    (hd : finrank ℝ E = k) (hm : ∀ i, v i ∈ L) :
    ZLattice.covolume L ≤ ∏ i, ‖v i‖ := by
  have hc : finrank ℝ E = Fintype.card (Fin k) := hd.trans (Fintype.card_fin k).symm
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv hc.symm
  have hb : ⇑b = v := by simp [b]
  have hl : span ℤ (Set.range b) ≤ L := by
    rw [hb]
    exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hm i)
  apply (covolume_antitone hl).trans
  let e := gramSchmidtOrthonormalBasis hc v
  have he : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (ZSpan.isAddFundamentalDomain b volume), ZSpan.measureReal_fundamentalDomain b volume e.toBasis,
      he, mul_one, hb, gramSchmidtOrthonormalBasis_det hc v, Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  exact (abs_real_inner_le_norm (e i) (v i)).trans_eq (by rw [e.orthonormal.1 i, one_mul])

end

variable {n k : ℕ} (P : Submodule ℚ (Fin n → ℚ))

theorem rationalHeight_le_prod_norm {v : Fin k → euclideanSpan P}
    (hv : LinearIndependent ℝ v) (hd : finrank ℚ P = k) (hm : ∀ i, v i ∈ euclideanSection P) :
    rationalHeight P ≤ ∏ i, ‖v i‖ :=
  covolume_le_prod_norm _ hv ((euclideanSpan_finrank P).trans hd) hm

noncomputable def euclideanIntVector (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (euclideanCoordinates n).symm (castRealVec n z)

/-- The columns need only generate the rational space, not its integral section. -/
theorem rationalHeight_le_columns {z : Fin k → Fin n → ℤ}
    (hi : LinearIndependent ℚ (castRatVec (Fin n) ∘ z))
    (hs : span ℚ (Set.range (castRatVec (Fin n) ∘ z)) = P) :
    rationalHeight P ≤ ∏ i, ‖euclideanIntVector (z i)‖ := by
  have hmem (i : Fin k) : euclideanIntVector (z i) ∈ euclideanSpan P := by
    change euclideanCoordinates n (euclideanIntVector (z i)) ∈ realSpan P
    rw [euclideanIntVector, ContinuousLinearEquiv.apply_symm_apply]
    apply (rationalToReal_mem_realSpan P (x := castRatVec (Fin n) (z i))).mpr
    rw [← hs]
    exact subset_span (Set.mem_range_self (f := castRatVec (Fin n) ∘ z) i)
  let v : Fin k → euclideanSpan P := fun i => ⟨_,hmem i⟩
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (euclideanSpan P).subtype
    exact (rationalToReal_linearIndependent hi).map'
      (euclideanCoordinates n).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (euclideanCoordinates n).symm.injective)
  have hd : finrank ℚ P = k := by rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
  change rationalHeight P ≤ ∏ i, ‖v i‖
  refine rationalHeight_le_prod_norm P hv hd fun i => ?_
  change euclideanCoordinates n (euclideanIntVector (z i)) ∈ realIntegerLattice n
  rw [euclideanIntVector, ContinuousLinearEquiv.apply_symm_apply]
  exact mem_realIntegerLattice.mpr ⟨z i,rfl⟩

theorem rationalHeight_le_pow {z : Fin k → Fin n → ℤ}
    (hi : LinearIndependent ℚ (castRatVec (Fin n) ∘ z))
    (hs : span ℚ (Set.range (castRatVec (Fin n) ∘ z)) = P) {R : ℝ}
    (hR : ∀ i, ‖euclideanIntVector (z i)‖ ≤ R) :
    rationalHeight P ≤ R ^ k := by
  refine (rationalHeight_le_columns P hi hs).trans ?_
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (euclideanIntVector (z i)))
      (fun i _ => hR i)

end Matrices
