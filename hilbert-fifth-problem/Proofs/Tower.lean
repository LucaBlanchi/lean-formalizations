module
public import Proofs.Stage
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter Topology Classical
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U : Set G}

namespace Stage
variable (a : Stage G)

omit [T2Space G] [LocallyCompactSpace G] in
theorem fibre (y : a.Q) : IsCompact {x | a.q x = y} := by
  obtain ⟨y,rfl⟩ := a.surj y
  have eq : {x | a.q x = a.q y} = ({y} : Set G)*a.K := by
    rw [← QuotientGroup.preimage_image_mk_eq_mul,image_singleton]
    rfl
  rw [eq]; exact isCompact_singleton.mul a.compact

omit [T2Space G] [LocallyCompactSpace G] in
theorem limit_cont {A : Type} [TopologicalSpace A] (x : A → G)
    (h : ∀ U ∈ 𝓝 (1:G), ∃ b : Stage G, (b.K : Set G) ⊆ U ∧ Continuous (b.q ∘ x)) :
    Continuous x := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_def.mpr
  intro W w
  have z : Continuous (fun p : G × G => p.1*p.2) := continuous_fst.mul continuous_snd
  obtain ⟨V,v,U,u,j⟩ := mem_nhds_prod_iff.mp
    (show (fun p : G × G => p.1*p.2) ⁻¹' W ∈ 𝓝 (x t,(1:G)) by
       exact z.continuousAt.preimage_mem_nhds (by simpa using w))
  obtain ⟨b,k,e⟩ := h U u
  filter_upwards [(e.tendsto t) (b.op.image_mem_nhds v)] with s hs
  have i : x s ∈ V * (b.K : Set G) := by
    rw [← QuotientGroup.preimage_image_mk_eq_mul]
    exact hs
  obtain ⟨g,hg,y,hy,m⟩ := i
  rw [mem_preimage,← m]
  exact j (show (g,y) ∈ V ×ˢ U from ⟨hg,k hy⟩)

variable [PreconnectedSpace G] [FirstCountableTopology G]

set_option maxHeartbeats 800000 in theorem liftLine (u : a.d.tangent) :
    ∃ γ : ℝ → G, Continuous γ ∧ γ 0 = 1 ∧ ∀ t, a.q (γ t) = (a.d.line u).α t := by
  obtain ⟨U,h⟩ := (𝓝 (1:G)).exists_antitone_basis
  let P := Σ b : Stage G, b.d.tangent
  have step (i : ℕ) (p : P) :
      ∃ q : P, (q.1.K : Set G) ⊆ U i ∧ ∃ e : q.1.K ≤ p.1.K,
        ∀ t, link e ((q.1.d.line q.2).α t) = (p.1.d.line p.2).α t := by
    obtain ⟨b,hb,hs⟩ := p.1.refine_stage (h.mem i)
    obtain ⟨v,hv⟩ := higher hb p.2
    exact ⟨⟨b,v⟩,hs,hb,fun t => (b.d.intertwine p.1.d (link hb) (link_cont hb) v t).trans
      (congrArg (fun w => (p.1.d.line w).α t) hv)⟩
  choose r z m w using step
  let s : ℕ → P := Nat.rec (motive:=fun _ => P) ⟨a,u⟩ r
  let T (t : ℝ) (i : ℕ) : Set G := {x | (s i).1.q x = ((s i).1.d.line (s i).2).α t}
  have ex (t : ℝ) : ∃ x, ∀ i, x ∈ T t i := by
    have d (i) : T t (i+1) ⊆ T t i := by
      intro x hx
      exact (congrArg (link (m i (s i))) hx).trans (w i (s i) t)
    have c (i) : IsCompact (T t i) := (s i).1.fibre _
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (T t) d (fun i => (s i).1.surj _) (c 0) (fun i => (c i).isClosed)
    exact ⟨x,mem_iInter.mp hx⟩
  choose f b using ex
  have j (t i) : (s i).1.q (f t) = ((s i).1.d.line (s i).2).α t := b t i
  have y : Continuous f := by
    apply limit_cont
    intro W hw
    obtain ⟨i,hi⟩ := h.mem_iff.mp hw
    refine ⟨(s (i+1)).1,(z i (s i)).trans hi,?_⟩
    rw [show (s (i+1)).1.q ∘ f = ((s (i+1)).1.d.line (s (i+1)).2).α from funext fun t => j t (i+1)]
    exact Probe.Flow.cont _
  have g (t) : a.q (f t) = (a.d.line u).α t := j t 0
  exact ⟨fun t => f t*(f 0)⁻¹,y.mul_const _,mul_inv_cancel _,fun t => by
    rw [map_mul,map_inv,g,g,Probe.Flow.zero,inv_one,mul_one]⟩
end Stage
end Gleason
