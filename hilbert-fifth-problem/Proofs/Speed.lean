module
public import Proofs.Functor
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


abbrev line (v : d.tangent) := Classical.choice (show Nonempty (d.Flow v.val) from v.property)
structure Speed (F : Ultrafilter I) (r : I → ℝ) (x : I → G) (v : d.tangent) : Prop where
  atOne : Tendsto x (F : Filter I) (𝓝 1)
  slope : Tendsto (fun i => r i • d.p (x i)) (F : Filter I) (𝓝 v.val)

variable {d}
omit [FiniteDimensional ℝ E] in
theorem Speed.only (a : d.Speed F r x u) (b : d.Speed F r x w) : u = w :=
  Subtype.ext (tendsto_nhds_unique a.slope b.slope)

omit [FiniteDimensional ℝ E] in
theorem Speed.mul (a : d.Speed F r x u) (b : d.Speed F r y w) :
    d.Speed F r (fun i => x i*y i) (u+w) :=
  ⟨by simpa using a.atOne.mul b.atOne,d.mulVel b.atOne a.slope b.slope⟩

omit [FiniteDimensional ℝ E] in
theorem Speed.inv (a : d.Speed F r x u) :
    d.Speed F r (fun i => (x i)⁻¹) (-u) :=
  ⟨by simpa using a.atOne.inv,d.invVel a.atOne a.slope⟩

omit [FiniteDimensional ℝ E] in
theorem Speed.smul {c : I → ℝ} {a : ℝ} (p : d.Speed F r x u) (h : Tendsto c L (𝓝 a)) :
    d.Speed F (fun i => c i * r i) x (a • u) :=
  ⟨p.atOne,by simpa only [smul_smul,Submodule.coe_smul_of_tower] using h.smul p.slope⟩

omit [FiniteDimensional ℝ E] in
theorem Speed.one : d.Speed F r (fun _ => 1) 0 :=
  ⟨tendsto_const_nhds,by simp [d.one]⟩

omit [FiniteDimensional ℝ E] in
theorem Speed.congr (a : d.Speed F r x u) (h : x =ᶠ[L] y) : d.Speed F r y u :=
  ⟨a.atOne.congr' h,a.slope.congr' (h.mono fun _ e => by rw [e])⟩

omit [FiniteDimensional ℝ E] in
theorem Speed.right (a : d.Speed F r x u) (b : Tendsto y L (𝓝 1)) :
    Tendsto (fun i => r i • (d.p (x i*y i)-d.p (y i))) L (𝓝 u.val) := d.diffVel b a.slope

theorem Speed.adOne (a : d.Speed F r x u) (b : Tendsto y L (𝓝 1)) :
    d.Speed F r (fun i => y i*x i*(y i)⁻¹) u :=
  ⟨by simpa using (b.mul a.atOne).mul b.inv, d.nearVel a.atOne b a.slope⟩

variable (d)
omit [FiniteDimensional ℝ E] in
theorem realVel (u : d.tangent) {b : I → ℝ} {a : ℝ}
    (h : Tendsto b L (𝓝 0)) (k : Tendsto (fun i => r i*b i) L (𝓝 a)) :
    d.Speed F r (fun i => (d.line u).α (b i)) (a • u) := by
  let f := d.line u
  refine ⟨by simpa [f.zero,Function.comp_def] using (f.cont.tendsto 0).comp h,?_⟩
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f:=L) fun i => eq_or_ne (b i) 0) with p|p
  · have e := tendsto_nhds_unique k (show Tendsto (fun i => r i*b i) L (𝓝 0) from
      tendsto_const_nhds.congr' (p.mono fun i t => by simp [t]))
    subst a; simp only [zero_smul,Submodule.coe_zero]
    exact tendsto_const_nhds.congr' (p.mono fun i t => by simp [t,Flow.zero,d.one])
  have z := f.slope.comp (tendsto_nhdsWithin_iff.mpr ⟨h,p⟩)
  apply (k.smul z).congr'
  exact p.mono fun i e => by simp [Function.comp_apply,mul_smul,smul_inv_smul₀ e,f]

abbrev seqF : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] (0:ℝ))
omit [FiniteDimensional ℝ E] in
theorem seq (v : d.tangent) : d.Speed seqF (fun t => t⁻¹) (d.line v).α v := by
  have l : (seqF : Filter ℝ) ≤ 𝓝[≠] 0 := Ultrafilter.of_le _
  have c := ((d.line v).cont.tendsto 0).mono_left (l.trans nhdsWithin_le_nhds)
  rw [Flow.zero] at c
  exact ⟨c,(d.line v).slope.mono_left l⟩

end Probe
end Gleason
