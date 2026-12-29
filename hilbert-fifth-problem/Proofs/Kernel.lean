module
public import Proofs.Trapping
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem kernel [CompactSpace G] {U : Set G} (u : IsOpen U) (o : (1:G) ∈ U) :
    ∃ (K : Subgroup G) (O : Set G), IsCompact (K : Set G) ∧ (K : Set G) ⊆ U ∧
      IsOpen O ∧ (K : Set G) ⊆ O ∧ cage O ⊆ (K : Set G) := by
  let I := {x : G // x ∉ U}
  have p (x : I) : ∃ K : Subgroup G, ∃ O : Set G, IsClosed (K : Set G) ∧ x.val ∉ K ∧
      IsOpen O ∧ (K : Set G) ⊆ O ∧ cage O ⊆ (K : Set G) := by
    obtain ⟨C,B,K,_,b,j,_,m,d,e,r,k⟩ :=
      separate (show x.val ≠ 1 from fun eq => x.property (eq.symm ▸ o))
    refine ⟨K,Bᶜ,k,fun h => m (r h),b.isClosed.isOpen_compl,?_,?_⟩
    · exact fun g h => disjoint_left.mp d (Set.pow_subset_pow_right j
        (by decide : (1:ℕ) ≤ 3) (by rw [pow_one]; exact r h))
    intro g hg
    by_contra ng
    obtain ⟨k,hk⟩ := e g ng
    exact (show g^k ∈ Bᶜ by simpa only [zpow_natCast] using hg (k:ℤ)) hk
  choose K O h using p
  have b : Uᶜ ⊆ ⋃ i, (K i : Set G)ᶜ := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(h ⟨x,hx⟩).2.1⟩
  obtain ⟨t,ht⟩ := u.isClosed_compl.isCompact.elim_finite_subcover _
    (fun i => (h i).1.isOpen_compl) b
  let N := ⨅ i : t, K i.val
  have nc : IsClosed (N : Set G) := by
    unfold N
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun i => (h i.val).1
  refine ⟨N,⋂ i : t, O i.val,nc.isCompact,?_,isOpen_iInter_of_finite
    (fun i => (h i.val).2.2.1),?_,?_⟩
  · intro x hx
    by_contra f
    obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (ht f)
    exact hh (Subgroup.mem_iInf.mp hx ⟨i,hi⟩)
  · exact fun x hx => mem_iInter.mpr fun i => (h i.val).2.2.2.1 (Subgroup.mem_iInf.mp hx i)
  · intro x hx
    exact Subgroup.mem_iInf.mpr fun i => (h i.val).2.2.2.2 (fun n => mem_iInter.mp (hx n) i)

theorem ambient [LocallyCompactSpace G] {U : Set G} (u : U ∈ 𝓝 (1:G)) :
    ∃ (K : Subgroup G) (O : Set G), IsCompact (K : Set G) ∧ (K : Set G) ⊆ U ∧
      IsOpen O ∧ (K : Set G) ⊆ O ∧ cage O ⊆ (K : Set G) := by
  obtain ⟨V,v,c,s⟩ := trapping u
  let H := (Subgroup.closure (cage V)).topologicalClosure
  have : CompactSpace H := isCompact_iff_compactSpace.mp c
  obtain ⟨K,O,k,b,h,j,t⟩ := kernel (v.openSet.preimage
    (show Continuous H.subtype from continuous_subtype_val)) (show (1:H).val ∈ V from v.one)
  obtain ⟨W,o,r⟩ := isOpen_induced_iff.mp h
  refine ⟨K.map H.subtype,V ∩ W,k.image (show Continuous H.subtype from continuous_subtype_val),
    ?_,v.openSet.inter o,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact s x.property
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨b hx,show x ∈ H.subtype ⁻¹' W by exact r.symm ▸ j hx⟩
  · intro x hx
    have m : x ∈ H := (Subgroup.closure (cage V)).le_topologicalClosure
      (Subgroup.subset_closure (fun n => (hx n).1))
    refine ⟨⟨x,m⟩,t (fun n => ?_),rfl⟩
    rw [← r]
    change H.subtype ((⟨x,m⟩ : H)^n) ∈ W
    rw [map_zpow]
    exact (hx n).2
end Gleason
