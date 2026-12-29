module
public import Proofs.Atlas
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


variable {d e f hf}
theorem Speed.send {u : d.tangent} (p : d.Speed F r g u)
    (e : Probe H D) (f : G →* H) (hf : Continuous f) :
    e.Speed F r (fun i => f (g i)) (d.push e f hf u) :=
  ⟨by simpa [Function.comp_def] using (hf.tendsto 1).comp p.atOne,d.pushVel e f hf p.atOne p.slope⟩

variable (d e f hf)
def derivative : d.tangent →ₗ[ℝ] e.tangent where
  toFun := d.push e f hf
  map_add' u w := (((d.seq u).mul (d.seq w)).send e f hf).only
    ((((d.seq u).send e f hf).mul ((d.seq w).send e f hf)).congr (Eventually.of_forall fun _ =>
      (map_mul f _ _).symm))
  map_smul' c u :=
    (((d.seq u).smul (tendsto_const_nhds (x:=c))).send e f hf).only
      (((d.seq u).send e f hf).smul (tendsto_const_nhds (x:=c)))

include hf
theorem intertwine (u : d.tangent) (t : ℝ) :
    f ((d.line u).α t) = (e.line (d.derivative e f hf u)).α t := by
  let c := d.maps e f hf (d.line u)
  exact congrFun (c.choose_spec.choose_spec.symm.trans
    (unique c.choose_spec.choose (e.line (d.derivative e f hf u)))) t

omit hf in
theorem zero_line (t : ℝ) : (d.line 0).α t = 1 :=
  congrFun (unique (d.line 0) ⟨fun _ => 1,by simp, continuous_const,by simp [d.one]⟩) t

omit [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ E] [IsTopologicalGroup H] [LocallyCompactSpace H] in
theorem closest (o : IsOpenMap f) {y : I → H} (h : Tendsto y L (𝓝 1)) :
    ∃ (x : I → G) (K : Set G), K ∈ 𝓝 (1:G) ∧ Tendsto x L (𝓝 1) ∧
      ∀ᶠ i in L, f (x i) = y i ∧ ∀ z ∈ K, f z = y i → ‖d.p (x i)‖ ≤ ‖d.p z‖ := by
  obtain ⟨K,k,t⟩ := exists_compact_mem_nhds (1:G)
  have ex (i : I) : ∃ w, y i ∈ f '' K → f w = y i ∧ ∀ z ∈ K, f z = y i → ‖d.p w‖ ≤ ‖d.p z‖ := by
    by_cases b : y i ∈ f '' K
    · obtain ⟨v,hv,eq⟩ := b
      obtain ⟨w,hw,a⟩ := (k.inter_right ((show IsClosed ({y i} : Set H) from isClosed_singleton).preimage hf)).exists_isMinOn
        ⟨v,hv,show v ∈ f ⁻¹' {y i} from eq⟩ d.cont.norm.continuousOn
      exact ⟨w,fun _ => ⟨hw.2,fun z hz e => a (show z ∈ K ∩ f ⁻¹' {y i} from ⟨hz,e⟩)⟩⟩
    exact ⟨1,fun e => (b e).elim⟩
  choose x p using ex
  have a {S : Set G} (s : S ∈ 𝓝 (1:G)) : ∀ᶠ i in L, y i ∈ f '' S :=
    h.eventually (show f '' S ∈ 𝓝 (1:H) by simpa only [map_one] using o.image_mem_nhds s)
  have b := (a t).mono p
  refine ⟨x,K,t,tendsto_def.mpr ?_,b⟩
  intro V hv
  obtain ⟨c,hc,g⟩ := d.small_one hv
  have l := d.cont.tendsto 1
  rw [d.one] at l
  filter_upwards [b,a (inter_mem t (l (Metric.ball_mem_nhds _ hc)))] with i hi hi'
  obtain ⟨z,hz,rfl'⟩ := hi'
  exact g _ ((hi.2 z hz.1 rfl').trans_lt (by simpa [Metric.mem_ball] using
    (show d.p z ∈ Metric.ball 0 c from hz.2)))
end Probe
end Gleason
