module

public import Matrices.FlagLiftQR
public import Matrices.AdaptedReducedPair

@[expose] public section


namespace Matrices
open Submodule Module Real
noncomputable section

variable {n r : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : ℕ → Submodule ℚ (Fin n → ℚ))

abbrev changedLattice := (euclideanIntegerLattice n).map (e.toLinearMap.restrictScalars ℤ)
abbrev changedFlag (i : ℕ) := (euclideanSpan (W i)).map e.toLinearMap

theorem changedLattice_full :
    span ℝ (changedLattice e : Set (EuclideanSpace ℝ (Fin n))) = ⊤ :=
  lattice_change_full (euclideanIntegerLattice n) IsZLattice.span_top e

theorem changedFlag_mono (hw : Monotone W) : Monotone (changedFlag e W) := by
  intro i j hij
  apply Submodule.map_mono
  apply Submodule.comap_mono
  apply span_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,hw hij x.property⟩,rfl⟩

theorem prefix_sum_step (m : Fin r → ℕ) (i : Fin r) :
    (∑ j with j.val < i.val, m j) + m i = ∑ j with j.val < i.val+1, m j := by
  have he : (Finset.univ.filter fun j : Fin r => j.val < i.val+1) =
      insert i (Finset.univ.filter fun j => j.val < i.val) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [he,Finset.sum_insert (by simp),add_comm]

theorem changedFlag_frames (m : Fin r → ℕ) (hm : ∑ i, m i = n)
    (hw : Monotone W) (hd : ∀ a, finrank ℚ (W a) = ∑ j with j.val < a, m j) :
    Nonempty (FlagFrames (changedLattice e) (changedFlag e W) m) := by
  have hh (i : ℕ) : finrank ℝ (changedFlag e W i) = ∑ j with j.val < i, m j :=
    (changedSection_finrank e (W i)).trans (hd i)
  apply flagFrames_nonempty (changedFlag_mono e W hw)
  · symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    rw [hh]
    simp
  · apply Submodule.eq_top_of_finrank_eq
    rw [hh,Finset.filter_true_of_mem (by intro i _; exact i.isLt),hm,finrank_euclideanSpace_fin]
  · intro i
    have hl := flagLayer_finrank _ _ (changedFlag_mono e W hw (Nat.le_succ i.val))
    rw [hh,hh,← prefix_sum_step m i] at hl
    exact Nat.add_left_cancel hl
  · intro i
    exact changedProjectedLattice_discrete e (W i.val)
  · intro i
    rw [show (changedLattice e).comap ((changedFlag e W (i.val+1)).subtype.restrictScalars ℤ) =
      changedSection e (W (i.val+1)) from (changedSection_eq _ _).symm]
    exact changedSection_span _ _

set_option maxHeartbeats 600000 in
theorem changedFlag_logs_lower {d : Fin r → ℕ}
    (F : FlagFrames (changedLattice e) (changedFlag e W) (flagSizes d))
    {C K T : ℝ} {a : ℕ} (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    (hK : 1 ≤ K) (hT : 2 ≤ T) (hh : ∀ i : Fin r, rationalHeight (W i.val) ≤ K * T^a)
    (hm : ∑ i, flagSizes d i = n) (i : Fin r) (j : Fin (flagSizes d i)) :
    -(log K + log C + n * log 2 + a * log T) ≤ F.logs i j := by
  let z : Fin (flagSizes d i) := ⟨0,Nat.succ_pos _⟩
  have hw : F.w i z ∈ flagLayerLattice (changedLattice e) (changedFlag e W i.val)
      (changedFlag e W (i.val+1)) := by
    have hf : F.v i z = F.w i z := (F.frame i).first_eq
    rw [← hf, ← F.intspan]
    exact subset_span (Set.mem_range_self _)
  have hn : (F.w i z).val ≠ 0 := fun h => (F.frame i).nz z (Subtype.ext h)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨_,0,hn⟩⟩
  have hp := rationalHeight_pos (W i.val)
  have hc := e.symm.norm_pos.trans_le hi
  have hk := zero_lt_one.trans_le hK
  have ht : 0 < T := by linarith
  have hmin : 1 / (K*T^a*C) ≤ ‖F.w i z‖ := by
    apply (one_div_le_one_div_of_le (mul_pos hp e.symm.norm_pos)
      (mul_le_mul (hh i) hi (norm_nonneg _) (by positivity))).trans
    let y : (changedFlag e W i.val)ᗮ := ⟨(F.w i z).val,(F.w i z).property.2⟩
    have hy : y ∈ changedProjectedLattice e (W i.val) :=
      flagLayerLattice_projected (changedLattice e) (changedFlag e W i.val)
        (changedFlag e W (i.val+1)) (F.mono (Nat.le_succ i.val)) hw
    have hy0 : y ≠ 0 := fun hyz => hn (congrArg Subtype.val hyz)
    have hmin' := changedProjectedLattice_minimum e (W i.val) (y := y) hy hy0
    change _ ≤ ‖y.val‖ at hmin'
    change _ ≤ ‖(F.w i z).val‖
    exact hmin' 
  have hl := log_le_log (by positivity) hmin
  rw [one_div,log_inv,log_mul (by positivity) hc.ne',log_mul hk.ne' (by positivity),log_pow] at hl
  have hz : z ≤ j := Nat.zero_le _
  have hb := log_le_log (norm_pos_iff.mpr ((F.frame i).nz z)) ((F.frame i).norm_w_le hz)
  rw [log_mul (by positivity) (norm_ne_zero_iff.mpr ((F.frame i).nz j)),log_pow] at hb
  have hj : ((j.val-z.val : ℕ) : ℝ) ≤ n := by
    have hj' : j.val-z.val ≤ n := (Nat.sub_le _ _).trans (j.isLt.le.trans
      ((Finset.single_le_sum (f := flagSizes d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans hm.le))
    exact_mod_cast hj'
  unfold FlagFrames.logs
  linarith [mul_le_mul_of_nonneg_right hj (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]

end
end Matrices
