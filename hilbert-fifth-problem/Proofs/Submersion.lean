module
public import Proofs.Differential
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

theorem onto (o : IsOpenMap f) : Function.Surjective (d.derivative e f hf) := by
  intro v
  let l := (seqF : Filter ℝ)
  have l0 : l ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  have lt0 : Tendsto id l (𝓝 (0:ℝ)) := l0.trans nhdsWithin_le_nhds
  obtain ⟨x,K,k,a,b⟩ := d.closest f hf o (e.seq v).atOne
  let s := fun t => |t| + ‖d.p (x t)‖
  have sm : Tendsto s l (𝓝 0) := by simpa [s] using lt0.abs.add (d.toZero a).norm
  have pos : ∀ᶠ t in l, 0 < s t :=
    (show ∀ᶠ t in l, t ≠ 0 from l0 self_mem_nhdsWithin).mono fun t ht => by unfold s; positivity
  let c := fun t => (s t)⁻¹*t
  let y := fun t => (s t)⁻¹ • d.p (x t)
  have z : ∀ᶠ t in l, ‖y t‖ + |c t| = 1 := pos.mono fun t p => by
    simp only [y,c,norm_smul,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos p,← mul_add]
    rw [add_comm ‖_‖]
    exact inv_mul_cancel₀ p.ne'
  obtain ⟨w,hw⟩ := extract (y:=y) (F:=seqF) (C:=1) (z.mono fun t ht => by
    linarith [abs_nonneg (c t)])
  obtain ⟨r,hr⟩ := extract (y:=c) (F:=seqF) (C:=1) (z.mono fun t ht => by
    rw [Real.norm_eq_abs];linarith [norm_nonneg (y t)])
  obtain ⟨q,_⟩ := d.integrateFlow a (r:=fun t => (s t)⁻¹) hw
  let u : d.tangent := ⟨w,⟨q⟩⟩
  have m : d.Speed seqF (fun t => (s t)⁻¹) x u := ⟨a,hw⟩
  have t : d.derivative e f hf u = r • v := (m.send e f hf).only
    ((e.realVel v lt0 hr).congr (b.mono fun _ h => h.1.symm))
  by_cases ne : r = 0
  · rw [ne,zero_smul] at t
    have line := d.realVel u (r:=fun t => (s t)⁻¹) sm
      (show Tendsto (fun t => (s t)⁻¹*s t) (seqF : Filter ℝ) (𝓝 1) from
        tendsto_const_nhds.congr' (pos.mono fun _ a => (inv_mul_cancel₀ a.ne').symm))
    rw [one_smul] at line
    have p := m.mul line.inv
    rw [add_neg_cancel] at p
    have eq : ‖w‖ + |r| = 1 := tendsto_nhds_unique (hw.norm.add hr.abs)
      (tendsto_const_nhds.congr' (z.mono fun _ ht => ht.symm))
    have h : ‖w‖ ≤ ‖(0 : E)‖ := by
      apply le_of_tendsto_of_tendsto hw.norm p.slope.norm
      filter_upwards [b,p.atOne k] with i hi hi'
      unfold y
      rw [norm_smul,norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply hi.2 _ hi'
      rw [map_mul,map_inv,d.intertwine e f hf u,t,e.zero_line,inv_one,mul_one,hi.1]
    simp [ne] at eq
    norm_num [eq] at h
  exact ⟨r⁻¹ • u,by rw [map_smul,t,inv_smul_smul₀ ne]⟩

theorem isolatedKernel (i : Function.Injective (d.derivative e f hf)) :
    ∀ᶠ g in 𝓝 (1:G), f g = 1 → g = 1 := by
  let V := {g | f g = 1}
  let r := fun g => ‖d.p g‖⁻¹
  have a : Tendsto (fun g => r g • d.p g) (𝓝[V] 1) (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro F l
    have t : Tendsto id (F : Filter G) (𝓝 (1:G)) := l.trans nhdsWithin_le_nhds
    obtain ⟨w,hw⟩ := extract (F:=F) (y:=fun g => r g • d.p g) (C:=1)
      (Eventually.of_forall fun g => by
        by_cases m : d.p g = 0
        · simp [m]
        simp [r,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr m)])
    obtain ⟨q,_⟩ := d.integrateFlow t (r:=r) hw
    let u : d.tangent := ⟨w,⟨q⟩⟩
    have m : d.Speed F r id u := ⟨t,hw⟩
    have h : d.derivative e f hf u = 0 :=
      (m.send e f hf).only (Speed.one.congr
        ((show ∀ᶠ g in (F : Filter G), f g = 1 from l self_mem_nhdsWithin).mono fun _ e => e.symm))
    have z : w = 0 := congrArg Subtype.val (i (h.trans (map_zero _).symm))
    rwa [z] at hw
  suffices ∀ᶠ g in 𝓝[V] (1:G), g = 1 from eventually_nhdsWithin_iff.mp this
  filter_upwards [a.eventually (Metric.ball_mem_nhds _ one_pos)] with g hg
  by_contra h
  have ne : d.p g ≠ 0 := fun t => h (d.injectZero t)
  simp [r,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)] at hg
end Probe
end Gleason
