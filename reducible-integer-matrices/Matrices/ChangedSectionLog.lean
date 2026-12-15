module

public import Matrices.SubspaceChange
public import Matrices.TransportMinimum
public import Matrices.ProjectedLogWindow

@[expose] public section


namespace Matrices
open Real Submodule Module ZLattice

variable {m n : ℕ} (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Submodule ℚ (Fin m → ℚ))

noncomputable def changedSection : Submodule ℤ ((euclideanSpan W).map e.toLinearMap) :=
  (euclideanSection W).map ((e.submoduleMap (euclideanSpan W)).toLinearMap.restrictScalars ℤ)

theorem changedSection_eq :
    changedSection e W = ((euclideanIntegerLattice m).map (e.toLinearMap.restrictScalars ℤ)).comap
      (((euclideanSpan W).map e.toLinearMap).subtype.restrictScalars ℤ) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,rfl⟩
  · rintro ⟨x,hx,he⟩
    change e x = y.val at he
    have hm : x ∈ euclideanSpan W := by
      obtain ⟨z,hz,hzy⟩ := y.property
      exact e.injective (hzy.trans he.symm) ▸ hz
    exact ⟨⟨x,hm⟩,hx,Subtype.ext he⟩

instance changedSection_discrete : DiscreteTopology (changedSection e W) :=
  lattice_change_discrete (euclideanSection W) (e.submoduleMap (euclideanSpan W))

theorem changedSection_span :
    span ℝ (changedSection e W : Set ((euclideanSpan W).map e.toLinearMap)) = ⊤ :=
  lattice_change_full _ (euclideanSection_span W) (e.submoduleMap (euclideanSpan W))

instance changedSection_isZLattice : IsZLattice ℝ (changedSection e W) :=
  ⟨changedSection_span e W⟩

theorem changedSection_covolume :
    (‖e.symm.toContinuousLinearMap‖ ^ finrank ℚ W)⁻¹ * rationalHeight W ≤
      covolume (changedSection e W) ∧
    covolume (changedSection e W) ≤ ‖e.toContinuousLinearMap‖ ^ finrank ℚ W * rationalHeight W := by
  rw [← euclideanSpan_finrank]
  exact subspace_covolume_comparison e (euclideanSpan W) (euclideanSection W)

theorem changedSection_minimum {C : ℝ} (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    {x : (euclideanSpan W).map e.toLinearMap} (hx : x ∈ changedSection e W)
    (h0 : x ≠ 0) : 1 / C ≤ ‖x‖ := by
  have hn : x.val ≠ 0 := fun he => h0 (Subtype.ext he)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨⟨x.val,0,hn⟩⟩
  rw [changedSection_eq] at hx
  rw [one_div]
  exact (inv_anti₀ e.symm.norm_pos hi).trans (transport_integer_minimum e hx hn)

theorem changed_section_log_window {C : ℝ} (hC : 1 ≤ C)
    (he : ‖e.toContinuousLinearMap‖ ≤ C) (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    {v w : Fin (n+1) → (euclideanSpan W).map e.toLinearMap}
    {u : Fin (n+1) → Fin (n+1) → ℝ} (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = changedSection e W) (i : Fin (n+1)) :
    |log ‖w i‖| ≤ (n+1 : ℝ) * log C + log (rationalHeight W) +
      (n+1 : ℝ) * (log C + n * log 2) := by
  have hspan : span ℝ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← changedSection_span e W, ← hs]
    exact span_le.mpr (span_le_restrictScalars ℤ ℝ _)
  have hd : finrank ℝ ((euclideanSpan W).map e.toLinearMap) = n + 1 := by
    have hh := finrank_span_eq_card hv
    rwa [hspan, finrank_top, Fintype.card_fin] at hh
  have hd' := (euclideanSpan_finrank W).symm.trans
    ((e.submoduleMap (euclideanSpan W)).toLinearEquiv.finrank_eq.trans hd)
  have hw : w 0 ∈ changedSection e W := by
    rw [← h.first_eq, ← hs]
    exact subset_span (Set.mem_range_self _)
  have hp := rationalHeight_pos W
  have hc := zero_lt_one.trans_le hC
  have hf := log_le_log (one_div_pos.mpr hc) (changedSection_minimum e W hi hw (h.nz 0))
  rw [one_div,log_inv] at hf
  have hprod : (∏ j, ‖w j‖) ≤ C ^ (n+1) * rationalHeight W := by
    rw [← h.covolume_eq hv hd hs]
    have hb := (changedSection_covolume e W).2
    rw [hd'] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he _) hp.le)
  have hl := log_le_log (Finset.prod_pos fun j _ => norm_pos_iff.mpr (h.nz j)) hprod
  rw [log_mul (pow_ne_zero _ hc.ne') hp.ne', log_pow, Nat.cast_add, Nat.cast_one] at hl
  exact h.log_window (log_nonneg hC)
    (add_nonneg (mul_nonneg (by positivity) (log_nonneg hC)) (log_nonneg (one_le_rationalHeight W)))
    hf hl i

end Matrices
