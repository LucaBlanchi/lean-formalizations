module

public import Proofs.Mixing

@[expose] public section

namespace JSJLocal

open Set Metric Topology Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {ξ x b : E} {ε : ℝ} {α : Type*} [TopologicalSpace α]
    {u : α} {f g : α → Cusp K} {t : α → ℝ}

theorem mixed_at_endpoint (hξ : ‖ξ‖ = 1) (he : 0 < ε) (hK : K ⊆ closedBall (0:E) 1)
    (hf : ContinuousAt f u) (hg : ContinuousAt g u) (ht : ContinuousAt t u)
    (h : ∀ a, t a ∈ Icc 0 1) (hx : (f u).val = ξ) (hu : t u = 0) :
    ∀ᶠ a in 𝓝 u, mix (f a).val (g a).val (t a) ∈ horo ξ ε := by
  by_cases hb : (g u).val = ξ
  · have hs := horo_open (K := K) hξ (show 0 < ε/4 by positivity)
    filter_upwards [hf (hs.mem_nhds (.inl hx)), hg (hs.mem_nhds (.inl hb))] with a ha hd
    exact mixed_close hξ he (hK (f a).mem) (hK (g a).mem) (h a).2 (h a).1 ha hd
  have hc : ContinuousAt (fun a => 2*t a * height ξ (g a).val) u := by
    exact (continuousAt_const.mul ht).mul
      ((continuousAt_const.sub (continuousAt_const.inner (cusp_val.continuousAt.comp hg))).pow _)
  have hd : ContinuousAt (fun a => ε * (1-t a) * ‖(f a).val-(g a).val‖^2) u :=
    (continuousAt_const.mul (continuousAt_const.sub ht)).mul
      (((cusp_val.continuousAt.comp hf).sub (cusp_val.continuousAt.comp hg)).norm.pow _)
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hb))
  have hl := hc.eventually_lt hd (by
    simp only [hx,hu,mul_zero,zero_mul,sub_zero,mul_one]
    exact mul_pos he (pow_pos hn _))
  filter_upwards [hf ((horo_open hξ (half_pos he)).mem_nhds (.inl hx)),hl] with a ha hh
  exact mixed_far hξ he (hK (g a).mem) (h a).2 (h a).1 ha hh

theorem mixed_continuousAt (hK : K ⊆ closedBall (0:E) 1)
    (hf : ContinuousAt f u) (hg : ContinuousAt g u) (ht : ContinuousAt t u)
    (h : ∀ a, t a ∈ Icc 0 1)
    {w : α → Cusp K} (hw : ∀ a, (w a).val = mix (f a).val (g a).val (t a)) :
    ContinuousAt w u := by
  have hm : ContinuousAt (fun a => (w a).val) u := by
    simp_rw [hw,mix]
    exact ((continuousAt_const.sub ht).smul (cusp_val.continuousAt.comp hf)).add
      (ht.smul (cusp_val.continuousAt.comp hg))
  have hh : ∀ S ∈ generators K, w u ∈ S → w ⁻¹' S ∈ 𝓝 u := by
    rintro _ (⟨U,hU,rfl⟩|⟨ξ,hξ,ε,he,rfl⟩) hu
    · exact hm (hU.mem_nhds hu)
    rcases hu with hu|hu
    · rw [hw] at hu
      change ∀ᶠ a in 𝓝 u, (w a).val ∈ horo ξ ε
      simp_rw [hw]
      have h₀ := hK (f u).mem
      have h₁ := hK (g u).mem
      rcases mixed_ideal h₀ h₁ (h u).1 (h u).2 hξ hu with ⟨hx,hb⟩|⟨hx,hz⟩|⟨hb,ho⟩
      · have hs := horo_open (K := K) hξ (show 0 < ε/4 by positivity)
        filter_upwards [hf (hs.mem_nhds (.inl hx)), hg (hs.mem_nhds (.inl hb))] with a ha hd
        exact mixed_close hξ he (hK (f a).mem) (hK (g a).mem) (h a).2 (h a).1 ha hd
      · exact mixed_at_endpoint hξ he hK hf hg ht h hx hz
      · have h' : ∀ a, 1 - t a ∈ Icc (0:ℝ) 1 :=
          fun a => ⟨sub_nonneg.mpr (h a).2, sub_le_self _ (h a).1⟩
        filter_upwards [mixed_at_endpoint hξ he hK hg hf (continuousAt_const.sub ht)
          h' hb (by simp [ho])] with a ha
        rwa [mix_symm]
    · have h₁ : ContinuousAt (fun a => height ξ (w a).val) u :=
        (continuousAt_const.sub (continuousAt_const.inner hm)).pow _
      have h₂ : ContinuousAt (fun a => ε * depth (w a).val) u :=
        continuousAt_const.mul (continuousAt_const.sub (hm.norm.pow _))
      exact (h₁.eventually_lt h₂ hu).mono fun _ e => .inr e
  intro S hs
  obtain ⟨V,hv,ho,hm'⟩ := mem_nhds_iff.mp hs
  apply mem_of_superset _ (preimage_mono hv)
  change TopologicalSpace.GenerateOpen (generators K) V at ho
  clear hv
  induction ho with
  | basic _ h => exact hh _ h hm'
  | univ => simp
  | inter _ _ _ _ h₁ h₂ => exact inter_mem (h₁ hm'.1) (h₂ hm'.2)
  | sUnion _ _ ih =>
    obtain ⟨V,hv,hv'⟩ := mem_sUnion.mp hm'
    exact mem_of_superset (ih V hv hv') (preimage_mono (subset_sUnion_of_mem hv))

end JSJLocal
