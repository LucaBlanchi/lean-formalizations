module

public import Matrices.ProjectedHeight
public import Matrices.LatticeChange
public import Matrices.CovolumeComparison

@[expose] public section


namespace Matrices
open Module Submodule MeasureTheory ZLattice
noncomputable section

variable {n : ℕ} {W U : Submodule ℚ (Fin n → ℚ)}

theorem complementary_projection (hc : IsCompl W U) :
    ∃ e : euclideanSpan U ≃L[ℝ] (euclideanSpan W)ᗮ,
      ∀ x, e x = (euclideanSpan W)ᗮ.orthogonalProjectionOnto x.val := by
  let P := euclideanSpan W
  let Q := euclideanSpan U
  let f := Pᗮ.orthogonalProjectionOnto.toLinearMap.comp Q.subtype
  have hd : finrank ℝ Q = finrank ℝ Pᗮ := by
    have hh := P.finrank_add_finrank_orthogonal
    have h := finrank_add_eq_of_isCompl hc
    simp [Q,P,euclideanSpan_finrank] at hh h ⊢
    omega
  have he : P ⊔ Q = ⊤ := by
    apply top_unique
    rw [← euclideanSpan_top]
    have hl : realSpan (⊤ : Submodule ℚ (Fin n → ℚ)) ≤
        (P ⊔ Q).comap (euclideanCoordinates n).symm.toLinearMap := by
      apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,hy,z,hz,hx⟩ := Submodule.mem_sup.mp
        (show x.val ∈ W ⊔ U from hc.codisjoint.eq_top.symm ▸ mem_top)
      change (euclideanCoordinates n).symm (rationalToReal n x.val) ∈ P ⊔ Q
      rw [← hx,map_add,map_add]
      apply Submodule.add_mem_sup
      · change euclideanCoordinates n ((euclideanCoordinates n).symm _) ∈ realSpan W
        rwa [ContinuousLinearEquiv.apply_symm_apply,rationalToReal_mem_realSpan]
      · change euclideanCoordinates n ((euclideanCoordinates n).symm _) ∈ realSpan U
        rwa [ContinuousLinearEquiv.apply_symm_apply,rationalToReal_mem_realSpan]
    intro x hx
    have hh := hl (show euclideanCoordinates n x ∈ realSpan ⊤ from hx)
    change (euclideanCoordinates n).symm (euclideanCoordinates n x) ∈ P ⊔ Q at hh
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hh
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,z,hz,hx⟩ := Submodule.mem_sup.mp (show x.val ∈ P ⊔ Q from he.symm ▸ mem_top)
    refine ⟨⟨z,hz⟩,?_⟩
    have hh := congrArg Pᗮ.orthogonalProjectionOnto hx
    rw [map_add, orthogonalProjectionOnto_orthogonal_apply_eq_zero hy,zero_add,
      orthogonalProjectionOnto_mem_subspace_eq_self] at hh
    exact hh
  exact ⟨(LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩).toContinuousLinearEquiv,
    fun _ => rfl⟩

theorem complementary_denominator (hc : IsCompl W U) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ rationalHeight W * rationalHeight U ∧
      ∀ z ∈ euclideanIntegerLattice n, ∃ y : euclideanSpan U, y ∈ euclideanSection U ∧
        d • z - y.val ∈ euclideanSpan W := by
  obtain ⟨e,he⟩ := complementary_projection hc
  let L := (euclideanSection U).map (e.toLinearMap.restrictScalars ℤ)
  let M := projectedLattice W
  have hd : DiscreteTopology L := lattice_change_discrete _ e
  have hl : IsZLattice ℝ L := ⟨lattice_change_full _ (euclideanSection_span U) e⟩
  have hin : L ≤ M := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,(he x).symm⟩
  let d := L.toAddSubgroup.relIndex M.toAddSubgroup
  have hh : covolume L / covolume M = (d:ℝ) :=
    covolume_div_covolume_eq_relIndex' L M hin
  have hp := div_pos (covolume_pos L volume) (covolume_pos M volume)
  rw [hh,Nat.cast_pos] at hp
  refine ⟨d,hp,?_,?_⟩
  · have hn : ‖e.toContinuousLinearMap‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      change ‖e x‖ ≤ ‖x‖
      rw [he]
      exact (euclideanSpan W)ᗮ.norm_orthogonalProjectionOnto_apply_le _
    have hb : covolume L ≤ rationalHeight U :=
      (covolume_comparison (euclideanSection U) e).2.trans
        (mul_le_of_le_one_left (rationalHeight_pos U).le (pow_le_one₀ (norm_nonneg e.toContinuousLinearMap) hn))
    rw [← hh]
    unfold M
    rw [projectedLattice_covolume, div_inv_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hb (rationalHeight_pos W).le
  · intro z hz
    let x := (euclideanSpan W)ᗮ.orthogonalProjectionOnto z
    have hx : x ∈ M := ⟨z,hz,rfl⟩
    have hdx : d • x ∈ L :=
      (L.toAddSubgroup.addSubgroupOf M.toAddSubgroup).nsmul_index_mem ⟨x,hx⟩
    obtain ⟨y,hy,hy'⟩ := hdx
    refine ⟨y,hy,?_⟩
    conv_lhs => rw [← orthogonal_orthogonal (euclideanSpan W)]
    rw [← orthogonalProjectionOnto_eq_zero_iff,map_sub,map_nsmul,← he y]
    exact sub_eq_zero.mpr hy'.symm

end
end Matrices
