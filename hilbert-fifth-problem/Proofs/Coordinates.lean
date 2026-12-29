module
public import Proofs.Frame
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

structure Coordinates where
  b : d.Jet d.tangent
  m : OpenPartialHomeomorph G d.tangent
  unit : 1 ∈ m.source
  origin : m 1 = 0
  back : ⇑m.symm = b.f
  reg : ∀ x ∈ m.target, (b.J x).IsInvertible

theorem make_coordinates (b : d.Jet d.tangent) (h : b.f 0 = 1)
    (e : b.J 0 = ContinuousLinearMap.id ℝ _) : ∃ c : d.Coordinates, c.b = b := by
  let := FiniteDimensional.complete ℝ d.tangent
  let k := d.frame_strict h e
  let a := k.toOpenPartialHomeomorph (d.chart ∘ b.f)
  obtain ⟨V,hV,W,hW,c⟩ := mem_nhds_prod_iff.mp d.chart_inj
  let U := interior (V ∩ W)
  have ho : IsOpen U := isOpen_interior
  have t : 1 ∈ U := mem_interior_iff_mem_nhds.mpr (inter_mem hV hW)
  have cj : Set.InjOn d.chart U := fun x hx y hy => c
    (show (x,y) ∈ V ×ˢ W from ⟨(interior_subset hx).1,(interior_subset hy).2⟩)
  let m := fun g => a.symm (d.chart g)
  let R := {x | (b.J x).IsInvertible}
  have o : IsOpen R := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage b.smooth.continuous
  let T := a.source ∩ (b.f ⁻¹' U ∩ R)
  have ot : IsOpen T := a.open_source.inter ((ho.preimage b.cont).inter o)
  have e0 : 0 ∈ a.source := k.mem_toOpenPartialHomeomorph_source
  have mm : m 1 = 0 := by
    have z := a.left_inv e0
    exact (congrArg (fun y => a.symm (d.chart y)) h.symm).trans z
  have z : 0 ∈ T := by
    refine ⟨e0,by simpa only [mem_preimage,h] using t,?_⟩
    change (b.J 0).IsInvertible
    rw [e];exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  let S := U ∩ (d.chart ⁻¹' a.target ∩ m ⁻¹' T)
  have mc (g : G) (hg : d.chart g ∈ a.target) : ContinuousAt m g :=
    (a.continuousAt_symm hg).comp d.chart_cont.continuousAt
  have os : IsOpen S := isOpen_iff_mem_nhds.mpr fun g hg =>
    inter_mem (ho.mem_nhds hg.1) (inter_mem (d.chart_cont.continuousAt.preimage_mem_nhds
      (a.open_target.mem_nhds hg.2.1)) ((mc g hg.2.1).preimage_mem_nhds (ot.mem_nhds hg.2.2)))
  have mt (x : d.tangent) (hx : x ∈ T) : m (b.f x) = x := a.left_inv hx.1
  have st : 1 ∈ S := by
    refine ⟨t,?_,show m 1 ∈ T from mm.symm ▸ z⟩
    change d.chart 1 ∈ a.target
    rw [← h]
    exact a.map_source e0
  let b0 : OpenPartialHomeomorph G d.tangent := {
    toFun := m
    invFun := b.f
    source := S
    target := T
    map_source' := fun _ h => h.2.2
    map_target' := fun x hx => ⟨hx.2.1,a.map_source hx.1,show m (b.f x) ∈ T by rw [mt x hx];exact hx⟩
    left_inv' := fun g hg => cj (show b.f (m g) ∈ U from (show m g ∈ T from hg.2.2).2.1) hg.1
      (a.right_inv hg.2.1)
    right_inv' := mt
    open_source := os
    open_target := ot
    continuousOn_toFun := fun g hg => (mc g hg.2.1).continuousWithinAt
    continuousOn_invFun := b.cont.continuousOn }
  exact ⟨⟨b,b0,st,mm,rfl,fun _ hx => hx.2.2⟩,rfl⟩

theorem coordinates : Nonempty d.Coordinates := by
  obtain ⟨b,h,e⟩ := d.frame
  exact ⟨(d.make_coordinates b h e).choose⟩
end Probe
end Gleason
