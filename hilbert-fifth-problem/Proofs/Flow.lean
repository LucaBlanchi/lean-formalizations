module
public import Proofs.Vectors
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


structure Flow (d : Probe G E) (v : E) where
  α : ℝ → G
  add : ∀ t u, α (t+u) = α t * α u
  cont : Continuous α
  slope : Tendsto (fun t : ℝ => t⁻¹ • d.p (α t)) (𝓝[≠] 0) (𝓝 v)

omit [IsTopologicalGroup G] in theorem flow_differential {α : ℝ → G}
    (h : ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, ‖t • v‖ < c → ‖d.p (α t) - t • v‖ ≤ a * ‖t • v‖) :
    Tendsto (fun t : ℝ => t⁻¹ • d.p (α t)) (𝓝[≠] 0) (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr;intro ε he
  let a := ε/(‖v‖+1)
  have ap : 0 < a := by unfold a;positivity
  obtain ⟨c,p,r⟩ := h a ap
  have t0 : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:={(0:ℝ)}ᶜ) (tendsto_id (x:=𝓝 (0:ℝ)))).smul_const v).norm
  filter_upwards [t0.eventually (gt_mem_nhds p),self_mem_nhdsWithin] with t ht nt
  have z : t ≠ 0 := nt
  rw [dist_eq_norm,show t⁻¹ • d.p (α t)-v = t⁻¹ • (d.p (α t)-t • v) by
    rw [smul_sub,inv_smul_smul₀ z],norm_smul,Real.norm_eq_abs,abs_inv]
  refine (mul_le_mul_of_nonneg_left (r t ht) (by positivity : 0 ≤ |t|⁻¹)).trans_lt ?_
  rw [norm_smul,Real.norm_eq_abs,← mul_assoc,mul_right_comm,← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr z),one_mul,mul_comm _ a]
  unfold a; rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)];linarith

variable [LocallyCompactSpace G] [T2Space G]
theorem integrateFlow (a : Tendsto g L (𝓝 1)) (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v)) :
    ∃ f : Flow d v, ∀ t, Tendsto (fun i => g i ^ ⌊t*r i⌋) L (𝓝 (f.α t)) := by
  choose α hα using d.integrate a h
  have add (t u : ℝ) : α (t+u) = α t * α u := by
    apply tendsto_nhds_unique (hα _)
    apply d.powTransfer (n:=fun i => ⌊t*r i⌋+⌊u*r i⌋) _ (d.round a h (t+u))
    · simpa only [zpow_add] using (hα t).mul (hα u)
    · simpa only [Int.cast_add,add_smul] using (d.round a h t).add (d.round a h u)
  have est (b : ℝ) (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, ‖t • v‖ < c → ‖d.p (α t) - t • v‖ ≤ b * ‖t • v‖ := by
    obtain ⟨c,p,e⟩ := d.linearZpow hb
    refine ⟨c,p,fun t ht => ?_⟩
    have z := d.round a h t
    apply le_of_tendsto_of_tendsto (((d.cont.tendsto _).comp (hα t)).sub z).norm (z.norm.const_mul b)
    filter_upwards [z.norm.eventually (gt_mem_nhds ht)] with i hi
    simp only [Function.comp_apply,norm_smul,Real.norm_eq_abs] at hi ⊢
    exact e _ _ hi
  have cp : Tendsto (fun t => d.p (α t)) (𝓝 0) (𝓝 0) := by
    obtain ⟨c,p,e⟩ := est 1 one_pos
    have t0 : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝 0) (𝓝 0) := by
      simpa using ((tendsto_id (α:=ℝ) (x:=𝓝 0)).smul_const v).norm
    rw [tendsto_iff_dist_tendsto_zero];simp only [dist_zero_right]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (show Tendsto (fun t : ℝ => ‖t • v‖+‖t • v‖) (𝓝 0) (𝓝 0) by simpa using t0.add t0)
    filter_upwards [t0.eventually (gt_mem_nhds p)] with t ht
    simpa using (norm_le_norm_sub_add (d.p (α t)) (t • v)).trans (add_le_add_left (e t ht) _)
  refine ⟨⟨α,add,continuous_iff_continuousAt.mpr fun t => ?_,d.flow_differential est⟩,hα⟩
  have m : Tendsto (fun x => x-t) (𝓝 t) (𝓝 0) := by simpa using (tendsto_id (x:=𝓝 t)).sub_const t
  simpa [ContinuousAt,Function.comp_def,← add] using ((d.tend cp).comp m).mul_const (α t)
theorem integrated (a : Tendsto g L (𝓝 1)) (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v)) :
    Nonempty (Flow d v) := ⟨(d.integrateFlow a h).choose⟩
end Probe
end Gleason
