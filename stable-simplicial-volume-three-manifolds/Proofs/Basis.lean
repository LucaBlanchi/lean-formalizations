module

public import Proofs.Hulls

@[expose] public section

namespace JSJLocal

open Set Metric Topology Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {ξ x b : E} {ε t : ℝ}

theorem horo_small (hξ : ‖ξ‖ = 1) (he : 0 < ε) :
    horo ξ ((ε^2/2)^2) ⊆ ball ξ ε := by
  intro x hx
  rcases hx with rfl|hx
  · exact mem_ball_self he
  rw [mem_ball,dist_eq_norm]
  have hpos : 0 < depth x := pos_of_mul_pos_right
    (lt_of_le_of_lt (sq_nonneg _) hx) (sq_nonneg _)
  have hle : depth x ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hbound := hx.trans_le (mul_le_of_le_one_right (sq_nonneg _) hle)
  unfold height at hbound
  have hh : 1 - inner ℝ ξ x < ε^2/2 := by
    by_contra! h
    exact hbound.not_ge (pow_le_pow_left₀ (by positivity) h _)
  have hs : ‖x - ξ‖^2 < ε^2 := by
    rw [norm_sub_sq_real,real_inner_comm,hξ]
    unfold depth at hpos
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 he.le hs

theorem horo_mono (he : 0 < ε) (h : ε ≤ t) : horo ξ ε ⊆ horo ξ t := by
  intro x hx
  rcases hx with hx|hx
  · exact .inl hx
  have hd : 0 < depth x := pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg _) hx) he.le
  exact .inr (hx.trans_le (mul_le_mul_of_nonneg_right h hd.le))

theorem cusp_basis (x : Cusp K) (hx : ‖x.val‖ = 1) :
    (𝓝 x).HasBasis (fun ε : ℝ => 0 < ε) (fun ε => Cusp.val ⁻¹' horo x.val ε) := by
  constructor
  intro S
  constructor
  · intro hs
    obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp hs
    clear hs
    change TopologicalSpace.GenerateOpen (generators K) U at ho
    induction ho generalizing S with
    | basic _ h =>
      rcases h with (⟨V,hv,rfl⟩|⟨ξ,_,r,hp,rfl⟩)
      · obtain ⟨r, hr, hvr⟩ := Metric.isOpen_iff.mp hv x.val hm
        exact ⟨(r^2/2)^2, by positivity, (preimage_mono ((horo_small hx hr).trans hvr)).trans hu⟩
      · have he : x.val = ξ := by
          rcases hm with he|he
          · exact he
          · have hh : 0 ≤ height ξ x.val := sq_nonneg _
            simp [depth,hx,hh.not_gt] at he
        rw [← he] at hu
        exact ⟨r,hp,hu⟩
    | univ => exact ⟨1,one_pos,(subset_univ _).trans hu⟩
    | inter U V _ _ h₁ h₂ =>
      obtain ⟨u,hup,hu'⟩ := h₁ (S := U) (subset_refl _) hm.1
      obtain ⟨v,hvp,hv'⟩ := h₂ (S := V) (subset_refl _) hm.2
      have hp := lt_min hup hvp
      exact ⟨min u v,hp,(subset_inter ((preimage_mono (horo_mono hp (min_le_left _ _))).trans hu')
        ((preimage_mono (horo_mono hp (min_le_right _ _))).trans hv')).trans hu⟩
    | sUnion S' _ ih =>
      obtain ⟨V,hv,hm'⟩ := mem_sUnion.mp hm
      exact ih V hv S ((subset_sUnion_of_mem hv).trans hu) hm'
  · rintro ⟨ε,he,hs⟩
    exact mem_of_superset ((horo_open hx he).mem_nhds (.inl rfl)) hs

end JSJLocal
