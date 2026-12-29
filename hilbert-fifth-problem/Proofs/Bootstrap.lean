module
public import Proofs.Coordinates
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise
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

variable {d} [FiniteDimensional ℝ X]
namespace Coordinates
variable (c : d.Coordinates)
  (z : X → G) (J : X → X →L[ℝ] d.tangent)
  (hc : Continuous z)
  (hs : ∀ {I : Type} {F : Ultrafilter I} {x y : I → X} {r : I → ℝ} {a u : X},
    Tendsto x (F : Filter I) (𝓝 a) → Tendsto y (F : Filter I) (𝓝 a) →
    Tendsto (fun i => r i • (x i - y i)) (F : Filter I) (𝓝 u) →
    d.Speed F r (fun i => z (x i) * (z (y i))⁻¹) (J a u))
include hc hs

theorem derivative {a : X} (ha : z a ∈ c.m.source) :
    HasStrictFDerivAt (c.m ∘ z) ((c.b.J (c.m (z a))).inverse.comp (J a)) a := by
  apply strictTest
  intro I F x y r u p q t
  have P := (hc.tendsto a).comp p
  have Q := (hc.tendsto a).comp q
  have o := c.m.open_source.mem_nhds ha
  have e := (c.m.continuousAt ha).tendsto
  apply normalize
  intro k l v hk h
  have vel := c.b.step (e.comp P) (e.comp Q) (r:=fun i => k i*r i)
    (u:=v) (by simpa only [smul_smul,Function.comp_def] using h)
  have f := (hs p q t).smul hk
  have m : l • J a u = c.b.J (c.m (z a)) v := by
    apply f.only
    apply vel.congr
    filter_upwards [P.eventually o,Q.eventually o] with i hi hj
    change z (x i) ∈ c.m.source at hi
    change z (y i) ∈ c.m.source at hj
    simp only [Function.comp_apply,← c.back,c.m.left_inv hi,c.m.left_inv hj]
  rw [ContinuousLinearMap.comp_apply,← map_smul]
  exact ((c.reg _ (c.m.map_source ha)).inverse_apply_eq.mpr m).symm

theorem smooth (hj : ContDiff ℝ ∞ J) {a : X} (ha : z a ∈ c.m.source) :
    ContDiffAt ℝ ∞ (c.m ∘ z) a := by
  let := FiniteDimensional.complete ℝ d.tangent
  let U := z ⁻¹' c.m.source
  have o : U ∈ 𝓝 a := (c.m.open_source.preimage hc).mem_nhds ha
  rw [contDiffAt_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨U,o, c.m.continuousOn.comp hc.continuousOn (fun _ x => x)⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_,⟨U,o,fun x hx => (c.derivative z J hc hs (a:=x) hx).hasFDerivAt⟩,?_⟩
    have j := (c.b.smooth.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.comp a ih
    have k := (c.reg _ (c.m.map_source ha)).contDiffAt_map_inverse (n:=(n:WithTop ℕ∞))
    exact (k.comp a j).clm_comp ((hj.of_le (by simp)).contDiffAt)
omit hc hs in
theorem jet (b : d.Jet X) {a : X} (h : b.f a ∈ c.m.source) :
    ContDiffAt ℝ ∞ (c.m ∘ b.f) a := c.smooth b.f b.J b.cont b.step b.smooth h
end Coordinates
end Probe
end Gleason
