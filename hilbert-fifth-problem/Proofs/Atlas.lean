module
public import Proofs.Bootstrap
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise Manifold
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
variable {d}
namespace Coordinates
variable (c : d.Coordinates)


def atPoint (g : G) : OpenPartialHomeomorph G d.tangent :=
  (Homeomorph.mulRight g).symm.toOpenPartialHomeomorph.trans c.m

@[instance_reducible] def space : ChartedSpace d.tangent G where
  atlas := range c.atPoint
  chartAt := c.atPoint
  mem_chart_source x := ⟨mem_univ _,show x*x⁻¹ ∈ c.m.source by rw [mul_inv_cancel];exact c.unit⟩
  chart_mem_atlas g := mem_range_self g

theorem atPoint_zero (g : G) : c.atPoint g g = 0 := by
  change c.m (g*g⁻¹) = 0
  rw [mul_inv_cancel,c.origin]

theorem back_zero : c.b.f 0 = 1 := by rw [← c.back,← c.origin,c.m.left_inv c.unit]

def parameter (g : G) := c.b.mul (Jet.fixed d _ g)

theorem atPoint_back (g : G) : ⇑(c.atPoint g).symm = (c.parameter g).f := by
  change (fun t => c.m.symm t * g) = (fun t => c.b.f t * g)
  rw [c.back]

theorem mjet [FiniteDimensional ℝ X] (g : G) (b : d.Jet X) {a : X}
    (h : b.f a ∈ (c.atPoint g).source) : ContDiffAt ℝ ∞ (c.atPoint g ∘ b.f) a :=
  c.jet (b.mul (Jet.fixed d _ g⁻¹)) h.2

theorem manifold : letI := c.space
    IsManifold 𝓘(ℝ,d.tangent) ∞ G := by
  let _ := c.space
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩ t ht
  change ContDiffWithinAt ℝ ∞ (c.atPoint h ∘ (c.atPoint g).symm) _ t
  have p : (c.atPoint g).symm t ∈ (c.atPoint h).source := ht.1.2
  rw [c.atPoint_back] at p ⊢
  exact (c.mjet h (c.parameter g) p).contDiffWithinAt

theorem lie : letI := c.space
    LieGroup 𝓘(ℝ,d.tangent) ∞ G := by
  let _ := c.space
  refine {toIsManifold := c.manifold, contMDiff_mul := ?_, contMDiff_inv := ?_}
  · intro z
    rw [contMDiffAt_iff]
    refine ⟨(continuous_fst.mul continuous_snd).continuousAt,?_⟩
    change ContDiffWithinAt ℝ ∞ (fun t : d.tangent × d.tangent =>
      c.atPoint (z.1*z.2) ((c.atPoint z.1).symm t.1 * (c.atPoint z.2).symm t.2)) _
      (c.atPoint z.1 z.1,c.atPoint z.2 z.2)
    rw [c.atPoint_zero,c.atPoint_zero,c.atPoint_back,c.atPoint_back]
    let b := ((c.parameter z.1).pre (ContinuousLinearMap.fst ℝ d.tangent d.tangent)).mul
      ((c.parameter z.2).pre (ContinuousLinearMap.snd ℝ d.tangent d.tangent))
    apply (c.mjet (z.1*z.2) b (a:=(0,0)) ?_).contDiffWithinAt
    have e : b.f (0,0) = z.1*z.2 := by simp [b,parameter,Jet.pre,Jet.mul,Jet.fixed,c.back_zero]
    rw [e];exact c.space.mem_chart_source _
  · intro z
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt,?_⟩
    change ContDiffWithinAt ℝ ∞ (fun t => c.atPoint z⁻¹ ((c.atPoint z).symm t)⁻¹) _ (c.atPoint z z)
    rw [c.atPoint_zero,c.atPoint_back]
    apply (c.mjet z⁻¹ (c.parameter z).inv (a:=0) ?_).contDiffWithinAt
    have e : (c.parameter z).inv.f 0 = z⁻¹ := by simp [parameter,Jet.inv,Jet.mul,Jet.fixed,c.back_zero]
    rw [e];exact c.space.mem_chart_source _
end Coordinates
end Probe
end Gleason
