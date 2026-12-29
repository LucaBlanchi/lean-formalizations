module
public import Proofs.Speed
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


abbrev conj (g : G) : G →* G := (MulAut.conj g).toMonoidHom
omit [LocallyCompactSpace G] [T2Space G] in
theorem conj_cont (g : G) : Continuous (conj g) :=
  show Continuous (fun x => g*x*g⁻¹) by fun_prop

abbrev ad (g : G) := d.push d (conj g) (conj_cont g)

variable {d}
theorem Speed.ad (p : d.Speed F r x u) (g : G) :
    d.Speed F r (fun i => g*x i*g⁻¹) (d.ad g u) :=
  ⟨by simpa using (p.atOne.const_mul g).mul_const g⁻¹,
    d.pushVel d _ (conj_cont g) p.atOne p.slope⟩

variable (d)
def Ad (g : G) : d.tangent →L[ℝ] d.tangent :=
  LinearMap.toContinuousLinearMap {
    toFun := d.ad g
    map_add' := fun u w => by
      have p := ((d.seq u).mul (d.seq w)).ad g
      apply p.only
      exact (((d.seq u).ad g).mul ((d.seq w).ad g)).congr (Eventually.of_forall fun i => by simp [mul_assoc])
    map_smul' := fun c u =>
      (((d.seq u).smul (tendsto_const_nhds (x:=c))).ad g).only
        (((d.seq u).ad g).smul (tendsto_const_nhds (x:=c))) }

variable {d}
theorem Speed.conjugate (p : d.Speed F r x u) {a : G} (b : Tendsto y L (𝓝 a)) :
    d.Speed F r (fun i => y i*x i*(y i)⁻¹) (d.Ad a u) := by
  have t := (p.ad a).adOne (show Tendsto (fun i => y i*a⁻¹) L (𝓝 1) by
    simpa using b.mul_const a⁻¹)
  exact t.congr (Eventually.of_forall fun i => by simp [mul_assoc])

variable (d)
theorem Ad_one : d.Ad 1 = ContinuousLinearMap.id ℝ _ := by
  ext u
  exact congrArg Subtype.val (((d.seq u).ad 1).only
    ((d.seq u).congr (Eventually.of_forall fun _ => by simp)))

theorem Ad_mul (a b : G) : d.Ad (a*b) = (d.Ad a).comp (d.Ad b) := by
  apply ContinuousLinearMap.ext; intro u
  apply ((d.seq u).ad (a*b)).only
  exact (((d.seq u).ad b).ad a).congr (Eventually.of_forall fun i => by simp [mul_assoc])

theorem Ad_cont : Continuous d.Ad := by
  rw [continuous_clm_apply]
  intro u
  apply continuous_iff_continuousAt.mpr;intro a
  let f := fun z : G × ℝ => z.2⁻¹ • d.p (z.1*(d.line u).α z.2*z.1⁻¹)
  have t : Tendsto f (𝓝 a ×ˢ (seqF : Filter ℝ)) (𝓝 (d.Ad a u).val) := by
    rw [tendsto_iff_ultrafilter]
    intro F hF
    have l := tendsto_snd.mono_left hF
    have v : d.Speed F (fun z => z.2⁻¹) (fun z => (d.line u).α z.2) u :=
      ⟨(d.seq u).atOne.comp l,(d.seq u).slope.comp l⟩
    exact (v.conjugate (tendsto_fst.mono_left hF)).slope
  apply Metric.tendsto_nhds.mpr;intro ε he
  obtain ⟨V,hV,T,hT,k⟩ := Filter.mem_prod_iff.mp
    (Metric.tendsto_nhds.mp t (ε/2) (half_pos he))
  filter_upwards [hV] with g hg
  have b : Tendsto (fun s => dist (f (g,s)) (d.Ad a u).val) (seqF : Filter ℝ)
      (𝓝 (dist (d.Ad g u).val (d.Ad a u).val)) :=
    (((d.seq u).ad g).slope.dist tendsto_const_nhds)
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact le_of_tendsto b (Eventually.mono hT fun x hx => le_of_lt (k (show (g,x) ∈ V ×ˢ T from ⟨hg,hx⟩)))
end Probe
end Gleason
