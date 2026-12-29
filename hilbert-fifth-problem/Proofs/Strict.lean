module
public import Proofs.Jet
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
variable [LocallyCompactSpace G] [T2Space G] [FiniteDimensional ℝ E]
variable {x y : I → G} {u w : d.tangent}
open scoped ContDiff
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


theorem strictTest [FiniteDimensional ℝ X] (f : X → Y) (a : X) (T : X →L[ℝ] Y)
    (test : ∀ {I : Type} {F : Ultrafilter I} {x y : I → X} {r : I → ℝ} {u : X},
    Tendsto x (F : Filter I) (𝓝 a) → Tendsto y (F : Filter I) (𝓝 a) →
    Tendsto (fun i => r i • (x i - y i)) (F : Filter I) (𝓝 u) →
    Tendsto (fun i => r i • (f (x i) - f (y i))) (F : Filter I) (𝓝 (T u))) :
    HasStrictFDerivAt f T a := by
  let r := fun z : X × X => ‖z.1-z.2‖⁻¹
  have t : Tendsto (fun z : X × X => r z • (f z.1 - f z.2 - T (z.1-z.2))) (𝓝 (a,a)) (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro F hF
    obtain ⟨u,hu⟩ := extract (y:=fun z : X × X => r z • (z.1-z.2)) (F:=F) (C:=1)
      (Eventually.of_forall fun z => by
        by_cases e : z.1-z.2 = 0
        · simp [e]
        simp [r,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)])
    have x : Tendsto Prod.fst (F : Filter (X × X)) (𝓝 a) := continuous_fst.continuousAt.mono_left hF
    have y : Tendsto Prod.snd (F : Filter (X × X)) (𝓝 a) := continuous_snd.continuousAt.mono_left hF
    simpa only [smul_sub,sub_self,map_sub,map_smul,Function.comp_def] using
      (test x y hu).sub ((T.continuous.tendsto u).comp hu)
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [t.eventually (Metric.ball_mem_nhds _ hc)] with z hz
  by_cases e : z.1-z.2 = 0
  · simp [sub_eq_zero.mp e]
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by unfold r; positivity : 0 ≤ r z)] at hz
  exact ((inv_mul_lt_iff₀ (norm_pos_iff.mpr e)).mp hz).le.trans_eq (mul_comm _ _)

def proj : E →L[ℝ] d.tangent :=
  (d.tangent.projectionOnto _ (d.tangent.exists_isCompl.choose_spec)).toContinuousLinearMap

theorem proj_id (x : d.tangent) : d.proj x = x :=
  Submodule.projectionOnto_apply_left _ _

def chart (x : G) := d.proj (d.p x)
theorem chart_one : d.chart 1 = 0 := by simp [chart,d.one]
theorem chart_cont : Continuous d.chart := d.proj.continuous.comp d.cont

variable {d}
theorem chart_diff {a b : I → G} (t : Tendsto b L (𝓝 1))
    (p : d.Speed F r (fun i => a i*(b i)⁻¹) u) :
    Tendsto (fun i => r i • (d.chart (a i)-d.chart (b i))) L (𝓝 u) := by
  simpa only [chart, Function.comp_def,inv_mul_cancel_right,map_smul,map_sub,d.proj_id]
    using (d.proj.continuous.tendsto _).comp (p.right t)

theorem chart_lift {a b : I → G} (s : Tendsto a L (𝓝 1)) (t : Tendsto b L (𝓝 1))
    (p : Tendsto (fun i => r i • (d.chart (a i)-d.chart (b i))) L (𝓝 u)) :
    d.Speed F r (fun i => a i*(b i)⁻¹) u := by
  have e : Tendsto (fun i => a i*(b i)⁻¹) L (𝓝 1) := by simpa using s.mul t.inv
  refine ⟨e,normalize ?_⟩
  intro c l z tc tz
  have y : Tendsto (fun i => (c i*r i) • d.p (a i*(b i)⁻¹)) L (𝓝 z) := by simpa [smul_smul] using tz
  let v : d.tangent := ⟨z,d.integrated e y⟩
  have q := chart_diff t (show d.Speed F (fun i => c i*r i) (fun i => a i*(b i)⁻¹) v from ⟨e,y⟩)
  have f : v = l • u := tendsto_nhds_unique q (by simpa only [smul_smul] using tc.smul p)
  exact congrArg Subtype.val f

end Probe
end Gleason
