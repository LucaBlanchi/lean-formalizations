module
public import Proofs.Strict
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


theorem chart_inj : ∀ᶠ z : G × G in 𝓝 (1,1), d.chart z.1 = d.chart z.2 → z.1 = z.2 := by
  let f := fun z : G × G => d.p (z.1*z.2⁻¹)
  let r := fun z => ‖f z‖⁻¹
  let T := {z : G × G | d.chart z.1 = d.chart z.2}
  have t : Tendsto (fun z => r z • f z) (𝓝[T] (1,1)) (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro F hF
    have l := hF.trans nhdsWithin_le_nhds
    have x : Tendsto Prod.fst (F : Filter (G × G)) (𝓝 (1:G)) := continuous_fst.continuousAt.mono_left l
    have y : Tendsto Prod.snd (F : Filter (G × G)) (𝓝 (1:G)) := continuous_snd.continuousAt.mono_left l
    have e : Tendsto (fun z => r z • (d.chart z.1 - d.chart z.2)) (F : Filter (G × G)) (𝓝 0) :=
      tendsto_const_nhds.congr' ((show ∀ᶠ z in (F : Filter (G × G)), d.chart z.1 = d.chart z.2 from
        hF self_mem_nhdsWithin).mono fun z hz => by simp [hz])
    exact (chart_lift x y e).slope
  suffices ∀ᶠ z in 𝓝[T] ((1:G),(1:G)), z.1 = z.2 from eventually_nhdsWithin_iff.mp this
  filter_upwards [t.eventually (Metric.ball_mem_nhds _ one_pos)] with z hz
  by_contra e
  have b : f z ≠ 0 := fun h => e (mul_inv_eq_one.mp (d.injectZero h))
  simp [r,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr b)] at hz

theorem frame :
    ∃ b : d.Jet d.tangent, b.f 0 = 1 ∧ b.J 0 = ContinuousLinearMap.id ℝ _ := by
  let B := Module.finBasis ℝ d.tangent
  have aux (s : Finset (Fin (Module.finrank ℝ d.tangent))) :
      ∃ b : d.Jet d.tangent, b.f 0 = 1 ∧ ∀ x, b.J 0 x = ∑ i ∈ s, B.repr x i • B i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Jet.fixed d _ 1,rfl,by simp [Jet.fixed]⟩
    | @insert i s hi ih =>
      obtain ⟨b,h,e⟩ := ih
      let f := (Jet.axis d (B i)).pre (B.coord i).toContinuousLinearMap
      have z : f.f 0 = 1 := by simp [f,Jet.pre,Jet.axis,Flow.zero]
      refine ⟨f.mul b,by simp [Jet.mul,z,h],fun x => ?_⟩
      simp only [Jet.mul,add_apply,ContinuousLinearMap.comp_apply,z,
        Ad_one,ContinuousLinearMap.id_apply,e,Finset.sum_insert hi]
      rfl
  obtain ⟨b,h,e⟩ := aux Finset.univ
  exact ⟨b,h,ContinuousLinearMap.ext fun x => (e x).trans (B.sum_repr x)⟩

theorem frame_strict {b : d.Jet d.tangent} (h : b.f 0 = 1) (e : b.J 0 = ContinuousLinearMap.id ℝ _) :
    HasStrictFDerivAt (d.chart ∘ b.f) (ContinuousLinearEquiv.refl ℝ d.tangent : d.tangent →L[ℝ] d.tangent) 0 := by
  apply strictTest
  intro I F x y r u p q t
  have z := b.step p q t
  rw [e] at z
  have w := (b.cont.tendsto 0).comp q
  rw [h] at w
  exact chart_diff w z

end Probe
end Gleason
