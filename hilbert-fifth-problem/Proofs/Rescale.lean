module
public import Proofs.Linear
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Probe
variable (d : Probe G E)
variable {I : Type} {F : Ultrafilter I} {g : I → G} {r : I → ℝ} {v : E}
local notation "L" => (F : Filter I)


theorem extract {y : I → E} {C : ℝ} [FiniteDimensional ℝ E] (h : ∀ᶠ i in L, ‖y i‖ ≤ C) :
    ∃ w, Tendsto y L (𝓝 w) := by
  let := FiniteDimensional.proper_real E
  obtain ⟨w,_,b⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall (0:E) C)
    (F.map y) (show ∀ᶠ i in L, y i ∈ Metric.closedBall (0:E) C by simpa [Metric.mem_closedBall])
  rw [Ultrafilter.coe_map] at b
  exact ⟨w,b⟩

theorem normalize {y : I → E} [FiniteDimensional ℝ E] {z : E}
    (h : ∀ (c : I → ℝ) (a : ℝ) (w : E), Tendsto c L (𝓝 a) →
      Tendsto (fun i => c i • y i) L (𝓝 w) → w = a • z) :
    Tendsto y L (𝓝 z) := by
  let c := fun i => (1 + ‖y i‖)⁻¹
  have p (i : I) : 0 < c i := by unfold c;positivity
  have a (i : I) : ‖c i • y i‖ + c i = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (p i)]
    unfold c;field_simp;ring
  obtain ⟨t,t0⟩ := extract (y:=c) (F:=F) (C:=1) (Eventually.of_forall fun i => by
    rw [Real.norm_eq_abs,abs_of_pos (p i)];linarith [a i,norm_nonneg (c i • y i)])
  obtain ⟨w,w0⟩ := extract (y:=fun i => c i • y i) (F:=F) (C:=1)
    (Eventually.of_forall fun i => by linarith [a i,p i])
  have e := h c t w t0 w0
  have ne : t ≠ 0 := by
    intro ht
    have d1 := tendsto_nhds_unique (w0.norm.add t0)
      (show Tendsto (fun i => ‖c i • y i‖+c i) L (𝓝 1) by simp only [a]; exact tendsto_const_nhds)
    simp [e,ht] at d1
  simpa only [e,inv_smul_smul₀ ne,inv_smul_smul₀ (p _).ne'] using (t0.inv₀ ne).smul w0

omit [IsTopologicalGroup G] in
theorem toZero (a : Tendsto g L (𝓝 1)) :
    Tendsto (fun i => d.p (g i)) L (𝓝 0) := by
  simpa only [Function.comp_def,d.one] using (d.cont.tendsto 1).comp a

theorem invVel (a : Tendsto g L (𝓝 1)) (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v)) :
    Tendsto (fun i => r i • d.p (g i)⁻¹) L (𝓝 (-v)) := by
  have z : Tendsto (fun i => r i • (d.p (g i)⁻¹ + d.p (g i))) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr;intro ε he
    let δ := ε/(‖v‖+1)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [a.eventually (d.inverse hδ),h.norm.eventually
      (gt_mem_nhds (show ‖v‖ < ‖v‖+1 by linarith))] with i b k
    rw [dist_zero_right,norm_smul]
    refine (mul_le_mul_of_nonneg_left b (norm_nonneg (r i))).trans_lt ?_
    rw [mul_left_comm,← norm_smul]
    exact (mul_lt_mul_of_pos_left k hδ).trans_eq (div_mul_cancel₀ _ (by positivity))
  simpa only [smul_add,add_sub_cancel_right, zero_sub] using z.sub h

omit [IsTopologicalGroup G] in theorem diffVel {y : I → G}
    (a : Tendsto y L (𝓝 1)) (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v)) :
    Tendsto (fun i => r i • (d.p (g i * y i) - d.p (y i))) L (𝓝 v) := by
  have z : Tendsto (fun i => r i • (d.p (g i*y i) - d.p (y i) - d.p (g i))) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr;intro ε he
    let δ := ε/(‖v‖+1)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [a.eventually (d.flat δ hδ),h.norm.eventually
      (gt_mem_nhds (show ‖v‖ < ‖v‖+1 by linarith))] with i b k
    rw [dist_zero_right,norm_smul]
    refine (mul_le_mul_of_nonneg_left (b _) (norm_nonneg (r i))).trans_lt ?_
    rw [mul_left_comm,← norm_smul]
    exact (mul_lt_mul_of_pos_left k hδ).trans_eq (div_mul_cancel₀ _ (by positivity))
  simpa only [smul_sub,sub_add_cancel,zero_add] using z.add h

end Probe
end Gleason
