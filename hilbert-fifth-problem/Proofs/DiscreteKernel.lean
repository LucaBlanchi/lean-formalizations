module
public import Proofs.Section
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

omit [FirstCountableTopology G] in
theorem collapsed (maximal : ∀ b : Stage G, b.rank ≤ a.rank)
    (h : IsPreconnected U) (t : 1 ∈ U) (k : U ⊆ (a.K : Set G)) :
    ∀ x ∈ U, x = 1 := by
  intro x hx
  by_contra e
  obtain ⟨b,hb,z⟩ := a.refine_stage (isOpen_compl_singleton.mem_nhds
    (show (1:G) ∈ ({x} : Set G)ᶜ from Ne.symm e))
  have eq : b.rank = a.rank := le_antisymm (maximal b)
    (LinearMap.finrank_le_finrank_of_surjective (higher hb))
  have d := b.d.isolatedKernel a.d (link hb) (link_cont hb)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr (higher hb))
  obtain ⟨V,v,o,p⟩ := mem_nhds_iff.mp d
  have y : b.q x ≠ 1 := fun r => z ((QuotientGroup.eq_one_iff x).mp r) rfl
  have j := h.image b.q b.cont.continuousOn
  have i : (1:b.Q) ∈ b.q '' U := ⟨1,t,map_one _⟩
  obtain ⟨g,⟨w,hw,rfl⟩,hw',n⟩ := j V {1}ᶜ o isOpen_compl_singleton
    (fun g _ => or_iff_not_imp_right.mpr fun ng => (show g = 1 from not_not.mp ng).symm ▸ p)
    ⟨1,i,p⟩ ⟨b.q x,⟨x,hx,rfl⟩,y⟩
  exact n (v hw' ((QuotientGroup.eq_one_iff w).mpr (k hw)))

theorem discrete [LocallyConnectedSpace G] (maximal : ∀ b : Stage G, b.rank ≤ a.rank) :
    ∀ᶠ x in 𝓝 (1:G), x ∈ a.K → x = 1 := by
  obtain ⟨c,σ,z,b,t⟩ := a.section_frame
  let V := a.q ⁻¹' c.m.source
  have h : V ∈ 𝓝 (1:G) :=
    (c.m.open_source.preimage a.cont).mem_nhds (by rw [mem_preimage,map_one];exact c.unit)
  let W := connectedComponentIn V 1
  have p := connectedComponentIn_subset V (1:G)
  have w : W ∈ 𝓝 (1:G) := connectedComponentIn_mem_nhds h
  let r := fun x => x * (σ (c.m (a.q x)))⁻¹
  have m : ContinuousOn r W := continuousOn_id.mul
    (z.comp_continuousOn (c.m.continuousOn.comp a.cont.continuousOn p)).inv
  have g : IsPreconnected (r '' W) := isPreconnected_connectedComponentIn.image _ m
  have q : r '' W ⊆ (a.K : Set G) := by
    rintro _ ⟨x,hx,rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change a.q (x*(σ (c.m (a.q x)))⁻¹) = 1
    rw [map_mul,map_inv,t,c.m.left_inv (p hx),mul_inv_cancel]
  have u : (1:G) ∈ r '' W := ⟨1,mem_of_mem_nhds w,by simp [r,c.origin,b]⟩
  filter_upwards [w] with x hx hK
  exact a.collapsed maximal g u q x ⟨x,hx,by
    have j : a.q x = 1 := (QuotientGroup.eq_one_iff _).mpr hK
    unfold r;rw [j,c.origin,b,inv_one,mul_one]⟩

theorem connected_nss [LocallyConnectedSpace G] {m : ℕ} (f : G → Grid.Space m) (h : U ∈ 𝓝 (1:G))
    (p : ContinuousOn f U) (j : InjOn f U) : NSS G := by
  let R := Set.range (Stage.rank (G:=G))
  obtain ⟨l,_⟩ := arbitrarily h
  have z : BddAbove R := ⟨m,by rintro _ ⟨b,rfl⟩;exact b.dimension_bound f h p j⟩
  obtain ⟨a,ma⟩ := Nat.sSup_mem (show R.Nonempty from ⟨_,l,rfl⟩) z
  have d := a.discrete (fun b => ma.symm ▸ le_csSup z (show b.rank ∈ R from ⟨b,rfl⟩))
  obtain ⟨V,v,c⟩ := a.small
  refine ⟨{x | x ∈ a.K → x = 1} ∩ a.q ⁻¹' V,
    inter_mem d ((a.cont.tendsto 1) (by rwa [map_one])),fun x hx => ?_⟩
  have u : x ∈ a.K := (QuotientGroup.eq_one_iff _).mp (c (a.q x) (fun i => by
    rw [← map_zpow];exact (hx i).2))
  exact (show x ∈ a.K → x = 1 by simpa using (hx 1).1) u
end Stage
end Gleason
