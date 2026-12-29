module

public import Proofs.Klein

@[expose] public section

namespace JSJLocal

noncomputable section

open Set Metric Topology ContinuousMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {ξ x b : E} {ε t : ℝ}

omit [InnerProductSpace ℝ E] in
theorem depth_pos (hx : x ∈ ball (0:E) 1) : 0 < depth x := by
  rw [mem_ball, dist_zero_right] at hx
  unfold depth
  nlinarith [norm_nonneg x]

theorem mix_interior (hx : x ∈ closedBall (0:E) 1) (hb : b ∈ ball (0:E) 1)
    (ht : 0 < t) (hu : t ≤ 1) : 0 < depth (mix x b t) := by
  rw [mem_closedBall, dist_zero_right] at hx
  have h : 0 ≤ depth x := by unfold depth; nlinarith [norm_nonneg x]
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) h)
    (mul_pos ht (depth_pos hb))).trans_le (depth_mix x b ht.le hu)

def retract (hK : Convex ℝ K) (hb : b ∈ K) (u : unitInterval × Cusp K) : Cusp K :=
  ⟨mix u.2.val b u.1, hK u.2.mem hb (sub_nonneg.mpr u.1.property.2) u.1.property.1 (sub_add_cancel _ _)⟩

theorem retract_continuous (hK : Convex ℝ K) (hb : b ∈ K)
    (h : K ⊆ closedBall (0:E) 1) (hi : b ∈ ball (0:E) 1) :
    Continuous (retract hK hb) := by
  let f := fun u : unitInterval × Cusp K => (retract hK hb u).val
  have ht : Continuous (fun u : unitInterval × Cusp K => (u.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous f :=
    (continuous_const.sub ht).smul (cusp_val.comp continuous_snd) |>.add (ht.smul continuous_const)
  apply continuous_generateFrom_iff.mpr
  rintro _ (⟨U,hU,rfl⟩ | ⟨ξ,hξ,ε,he,rfl⟩)
  · exact hU.preimage hf
  change IsOpen (f ⁻¹' horo ξ ε)
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  rcases hu with hu|hu
  · have h0 : (u.1:ℝ) = 0 := by
      by_contra hn
      have hh := mix_interior (h u.2.mem) hi (lt_of_le_of_ne u.1.property.1 (Ne.symm hn))
        u.1.property.2
      change 0 < depth (f u) at hh
      simp [hu,depth,hξ] at hh
    have hu' : u.2.val = ξ := by simpa [f,retract,mix,h0] using hu
    have hnb := (isOpen_lt (((continuous_const (y := (2:ℝ))).mul ht).mul (continuous_const (y := height ξ b)))
      (continuous_const (y := ε * depth b)))
    have hh : {u : unitInterval × Cusp K | 2*(u.1:ℝ)*height ξ b < ε * depth b} ∈ 𝓝 u := by
      refine hnb.mem_nhds ?_
      simpa [h0] using mul_pos he (depth_pos hi)
    have hξ' : {u : unitInterval × Cusp K | u.2.val ∈ horo ξ (ε/2)} ∈ 𝓝 u :=
      ((horo_open (K := K) hξ (half_pos he)).preimage continuous_snd).mem_nhds (.inl hu')
    filter_upwards [hh,hξ'] with v hv hv'
    exact horo_mix hξ he hv' v.1.property.1 v.1.property.2 hv
  · have h₁ : Continuous (fun v => height ξ (f v)) := by
      unfold height
      exact (continuous_const.sub (continuous_const.inner hf)).pow _
    have h₂ : Continuous (fun v => ε * depth (f v)) :=
      continuous_const.mul (continuous_const.sub (hf.norm.pow _))
    exact Filter.mem_of_superset ((isOpen_lt h₁ h₂).mem_nhds hu) (fun _ hx => .inr hx)

theorem contractible_point (hK : Convex ℝ K) (hb : b ∈ K)
    (h : K ⊆ closedBall (0:E) 1) (hi : b ∈ ball (0:E) 1) :
    ContractibleSpace (Cusp K) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨b,hb⟩,⟨⟨⟨retract hK hb, retract_continuous hK hb h hi⟩, ?_, ?_⟩⟩⟩
  · rintro ⟨x,hx⟩
    simp [retract,mix]
  · intro x
    simp [retract,mix]

end
end JSJLocal
