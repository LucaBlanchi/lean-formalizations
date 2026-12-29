module
public import Proofs.Unique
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
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (e : Probe H D) (f : G →* H) (hf : Continuous f)
include hf

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem lifts {w : D} (a : Tendsto g L (𝓝 1)) (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v))
    (k : Tendsto (fun i => r i • e.p (f (g i))) L (𝓝 w)) :
    ∃ (x : d.Flow v) (y : e.Flow w), y.α = f ∘ x.α := by
  obtain ⟨x,xx⟩ := d.integrateFlow a h
  have t : Tendsto (fun i => f (g i)) L (𝓝 1) := by simpa [Function.comp_def] using (hf.tendsto 1).comp a
  obtain ⟨y,yy⟩ := e.integrateFlow t k
  refine ⟨x,y,funext fun s => tendsto_nhds_unique (yy s) ?_⟩
  simpa only [Function.comp_def,map_zpow] using (hf.tendsto _).comp (xx s)

theorem transport (a : Tendsto g L (𝓝 1)) (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 v)) :
    ∃ w, Tendsto (fun i => r i • e.p (f (g i))) L (𝓝 w) := by
  let y := fun i => r i • e.p (f (g i))
  let c := fun i => (1 + ‖y i‖)⁻¹
  have p (i : I) : 0 < c i := by unfold c;positivity
  have b (i : I) : ‖c i • y i‖ + c i = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (p i)]
    unfold c;field_simp;ring
  obtain ⟨t,t0⟩ := extract (y:=c) (F:=F) (C:=1) (Eventually.of_forall fun i => by
    rw [Real.norm_eq_abs,abs_of_pos (p i)];linarith [b i,norm_nonneg (c i • y i)])
  obtain ⟨w,w0⟩ := extract (y:=fun i => c i • y i) (F:=F) (C:=1)
    (Eventually.of_forall fun i => by linarith [b i,p i])
  have ne : t ≠ 0 := by
    intro ht
    have d1 := tendsto_nhds_unique (w0.norm.add t0)
      (show Tendsto (fun i => ‖c i • y i‖+c i) L (𝓝 1) by simp only [b]; exact tendsto_const_nhds)
    obtain ⟨x,z,hz⟩ := d.lifts e f hf a (r:=fun i => c i*r i) (v:=0) (w:=w)
      (by simpa only [smul_smul,ht,zero_smul] using t0.smul h)
      (by simpa only [y,smul_smul] using w0)
    have xx : x.α = fun _ => 1 :=
      unique x ⟨fun _ => 1,by simp, continuous_const,by simp [d.one]⟩
    have l := z.slope
    rw [hz,xx] at l
    have wz : w = 0 := tendsto_nhds_unique l (by simp [e.one])
    simp [wz,ht] at d1
  refine ⟨t⁻¹ • w,?_⟩
  simpa only [inv_smul_smul₀ (p _).ne'] using (t0.inv₀ ne).smul w0

theorem maps (x : d.Flow v) : ∃ w, ∃ y : e.Flow w, y.α = f ∘ x.α := by
  let D := Ultrafilter.of (𝓝[≠] (0:ℝ))
  have l : (D : Filter ℝ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  have c := (x.cont.tendsto 0).mono_left (l.trans nhdsWithin_le_nhds)
  rw [x.zero] at c
  obtain ⟨w,z⟩ := d.transport e f hf c (x.slope.mono_left l)
  obtain ⟨u,y,h⟩ := d.lifts e f hf c (x.slope.mono_left l) z
  exact ⟨w,y,by rw [h,unique u x]⟩

def push (v : d.tangent) : e.tangent :=
  let x := Classical.choice (show Nonempty (d.Flow v.val) from v.property)
  ⟨(d.maps e f hf x).choose,⟨(d.maps e f hf x).choose_spec.choose⟩⟩

theorem pushVel {u : d.tangent} (a : Tendsto g L (𝓝 1))
    (h : Tendsto (fun i => r i • d.p (g i)) L (𝓝 u.val)) :
    Tendsto (fun i => r i • e.p (f (g i))) L (𝓝 (d.push e f hf u).val) := by
  obtain ⟨w,z⟩ := d.transport e f hf a h
  obtain ⟨x,y,k⟩ := d.lifts e f hf a h z
  let b := Classical.choice (show Nonempty (d.Flow u.val) from u.property)
  let c := d.maps e f hf b
  have q := c.choose_spec.choose.slope
  have cy : c.choose_spec.choose.α = y.α := c.choose_spec.choose_spec.trans (by rw [k, unique x b])
  rw [cy] at q
  change Tendsto _ _ (𝓝 c.choose)
  rw [← tendsto_nhds_unique y.slope q];exact z
end Probe
end Gleason
