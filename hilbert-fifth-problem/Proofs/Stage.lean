module
public import Proofs.NSS
public import Proofs.Submersion
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter Topology Classical
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U : Set G}


structure Stage (G : Type) [Group G] [TopologicalSpace G] where
  K : Subgroup G
  normal : K.Normal
  compact : IsCompact (K : Set G)
  small : NSS (G ⧸ K)
attribute [instance] Stage.normal

namespace Stage
variable (a b : Stage G)
abbrev Q := G ⧸ a.K
instance closed : IsClosed (a.K : Set G) := a.compact.isClosed
abbrev q : G →* a.Q := QuotientGroup.mk' a.K
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem cont : Continuous a.q := QuotientGroup.continuous_mk
omit [T2Space G] [LocallyCompactSpace G] in
theorem op : IsOpenMap a.q := QuotientGroup.isOpenMap_coe
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem surj : Function.Surjective a.q := QuotientGroup.mk_surjective

theorem arbitrarily [PreconnectedSpace G] (u : U ∈ 𝓝 (1:G)) :
    ∃ a : Stage G, (a.K : Set G) ⊆ U := by
  obtain ⟨D,o,N,n,k,r,V,v,t⟩ := quotient u
  have top : (D : Set G) = univ :=
    (show IsClopen (D : Set G) from ⟨D.isClosed_of_isOpen o,o⟩).eq_univ ⟨1,D.one_mem⟩
  let j : G →* D := (MonoidHom.id G).codRestrict D fun x => show x ∈ (D : Set G) by simp [top]
  have i : Continuous j := continuous_id.subtype_mk _
  let M := N.map D.subtype
  have e (x : G) : x ∈ M ↔ j x ∈ N := by
    refine ⟨?_,fun h => ⟨j x,h,rfl⟩⟩
    rintro ⟨y,w,rfl⟩;exact w
  have m : M.Normal := n.map D.subtype (fun x => ⟨j x,rfl⟩)
  let f := (QuotientGroup.mk' N).comp j
  have l : Continuous f := QuotientGroup.continuous_mk.comp i
  have z : f ⁻¹' V ∈ 𝓝 (1:G) := (l.tendsto 1) (by rwa [map_one])
  refine ⟨⟨M,m,k.image (show Continuous D.subtype from continuous_subtype_val),
    QuotientGroup.mk '' (f ⁻¹' V),?_,?_⟩,r⟩
  · have g := (QuotientGroup.isOpenMap_coe (N:=M)).image_mem_nhds z
    exact g
  intro x hx
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  apply (QuotientGroup.eq_one_iff x).mpr
  rw [e,← QuotientGroup.eq_one_iff]
  apply t
  intro i
  obtain ⟨w,hw,qw⟩ := hx i
  rw [← QuotientGroup.mk_zpow] at qw
  have g : f w = f (x^i) := QuotientGroup.eq.mpr (by
    rw [← map_inv,← map_mul];exact (e _).mp (QuotientGroup.eq.mp qw))
  rw [map_zpow] at g
  exact g ▸ (show f w ∈ V from hw)

theorem refine_stage [PreconnectedSpace G] (u : U ∈ 𝓝 (1:G)) :
    ∃ b : Stage G, b.K ≤ a.K ∧ (b.K : Set G) ⊆ U := by
  obtain ⟨V,v,t⟩ := a.small
  obtain ⟨b,h⟩ := arbitrarily (inter_mem u ((a.cont.tendsto 1) (show V ∈ 𝓝 (a.q 1) by rwa [map_one])))
  refine ⟨b,fun x hx => (QuotientGroup.eq_one_iff x).mp (t (a.q x) ?_),fun _ p => (h p).1⟩
  intro n
  rw [← map_zpow]
  exact (h (b.K.zpow_mem hx n)).2

variable {a b}
def link (h : b.K ≤ a.K) : b.Q →* a.Q := QuotientGroup.map _ _ (MonoidHom.id G) h
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem commute (h : b.K ≤ a.K) (x : G) : link h (b.q x) = a.q x := rfl
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem link_cont (h : b.K ≤ a.K) : Continuous (link h) :=
  (QuotientGroup.isQuotientMap_mk b.K).continuous_iff.mpr a.cont
omit [T2Space G] [LocallyCompactSpace G] in
theorem link_open (h : b.K ≤ a.K) : IsOpenMap (link h) :=
  IsOpenMap.of_comp b.cont b.surj a.op

variable (a)
abbrev I := (instrument a.small).choose
abbrev d : Probe a.Q (a.I → ℝ) := (instrument a.small).choose_spec.some
abbrev rank := Module.finrank ℝ a.d.tangent

variable {a}
theorem higher (h : b.K ≤ a.K) :
    Function.Surjective (b.d.derivative a.d (link h) (link_cont h)) :=
  b.d.onto a.d _ _ (link_open h)
end Stage
end Gleason
