module
public import Proofs.Tower
public import Proofs.Covering
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter Topology Classical
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U : Set G}

namespace Stage
variable (a : Stage G)
variable [PreconnectedSpace G] [FirstCountableTopology G]
open Probe

set_option maxHeartbeats 600000 in
theorem section_frame :
    ∃ (c : a.d.Coordinates) (σ : a.d.tangent → G), Continuous σ ∧ σ 0 = 1 ∧
      ∀ x, a.q (σ x) = c.m.symm x := by
  let B := Module.finBasis ℝ a.d.tangent
  have aux (s : Finset (Fin a.rank)) :
      ∃ (b : a.d.Jet a.d.tangent) (σ : a.d.tangent → G), Continuous σ ∧ σ 0 = 1 ∧
        (∀ x, a.q (σ x) = b.f x) ∧ (∀ x, b.J 0 x = ∑ i ∈ s, B.repr x i • B i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Jet.fixed a.d _ 1,fun _ => 1,continuous_const,rfl,fun _ => map_one a.q,
        by simp [Jet.fixed]⟩
    | @insert i s hi ih =>
      obtain ⟨b,σ,c,o,q,e⟩ := ih
      obtain ⟨γ,h,z,w⟩ := a.liftLine (B i)
      let T := (B.coord i).toContinuousLinearMap
      let f := (Jet.axis a.d (B i)).pre T
      have m : f.f 0 = 1 := by simp [f,Jet.pre,Jet.axis,Flow.zero]
      refine ⟨f.mul b,fun t => γ (T t)*σ t,(h.comp T.continuous).mul c,by simp [o,z],?_,?_⟩
      · intro x; rw [map_mul,w,q];rfl
      intro x
      simp only [Jet.mul,add_apply,ContinuousLinearMap.comp_apply,m,
        Ad_one,ContinuousLinearMap.id_apply,e,Finset.sum_insert hi]
      rfl
  obtain ⟨b,σ,c,z,t,j⟩ := aux Finset.univ
  have e : b.J 0 = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun x => (j x).trans (B.sum_repr x)
  obtain ⟨u,h⟩ := a.d.make_coordinates b (by rw [← t,z,map_one]) e
  exact ⟨u,σ,c,z,fun x => by rw [u.back,h,t]⟩

theorem dimension_bound {m : ℕ} (f : G → Grid.Space m) (h : U ∈ 𝓝 (1:G))
    (p : ContinuousOn f U) (j : InjOn f U) : a.rank ≤ m := by
  obtain ⟨c,σ,z,b,t⟩ := a.section_frame
  let T : Grid.Space a.rank ≃L[ℝ] a.d.tangent :=
    (Module.finBasis ℝ a.d.tangent).equivFun.toContinuousLinearEquiv.symm
  let l := σ ∘ T
  have w : Continuous l := z.comp T.continuous
  have k : l ⁻¹' U ∩ T ⁻¹' c.m.target ∈ 𝓝 0 := by
    apply inter_mem
    · exact (w.tendsto 0) (by simpa [l,b] using h)
    · apply T.continuous.tendsto
      rw [map_zero,← c.origin]
      exact c.m.open_target.mem_nhds (c.m.map_source c.unit)
  apply Grid.dimension_sharp (f ∘ l) k (p.comp w.continuousOn (fun _ hx => hx.1))
  intro x hx y hy e
  have g : a.q (σ (T x)) = a.q (σ (T y)) := congrArg a.q (j hx.1 hy.1 e)
  rw [t,t] at g
  exact T.injective (c.m.symm.injOn hx.2 hy.2 g)
end Stage
end Gleason
