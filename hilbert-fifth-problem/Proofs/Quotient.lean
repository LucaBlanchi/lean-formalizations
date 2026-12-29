module
public import Proofs.Kernel
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}

theorem quotient (u : U ∈ 𝓝 (1:G)) :
    ∃ D : Subgroup G, IsOpen (D : Set G) ∧ ∃ N : Subgroup D, ∃ _ : N.Normal,
      IsCompact (N : Set D) ∧ (N.map D.subtype : Set G) ⊆ U ∧
      ∃ V ∈ 𝓝 (1 : D ⧸ N), ∀ x : D ⧸ N, (∀ n : ℤ, x^n ∈ V) → x = 1 := by
  obtain ⟨K,O,k,b,o,j,t⟩ := ambient u
  let f (z : G × G) := z.1*z.2*z.1⁻¹
  let g (z : G × G) := z.1*z.2
  have c : Continuous f := by unfold f; fun_prop
  have a : Continuous g := by unfold g; fun_prop
  have p : {(1:G)} ×ˢ (K : Set G) ⊆ (f ⁻¹' O) ∩ (g ⁻¹' O) := by
    rintro ⟨_,x⟩ ⟨rfl,hx⟩
    exact ⟨by simpa [f] using j hx,by simpa [g] using j hx⟩
  obtain ⟨W,T,w,_,z,r,l⟩ := generalized_tube_lemma isCompact_singleton k
    ((o.preimage c).inter (o.preimage a)) p
  have m (x : G) (hx : x ∈ W) (y : G) (hy : y ∈ K) : x*y*x⁻¹ ∈ K := by
    apply t
    intro n
    rw [← MulAut.conj_apply,← map_zpow,MulAut.conj_apply]
    exact (l (show (x,y^n) ∈ W ×ˢ T from ⟨hx,r (K.zpow_mem hy n)⟩)).1
  let D := Subgroup.normalizer (K : Set G)
  have d : IsOpen (D : Set G) := by
    apply D.isOpen_of_mem_nhds (g:=1)
    apply mem_of_superset ((w.inter w.inv).mem_nhds
      (show (1:G) ∈ W ∩ W⁻¹ from ⟨z rfl,by simpa using z (show (1:G) ∈ {1} from rfl)⟩))
    intro x h
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    refine ⟨m x h.1 y,fun hy => ?_⟩
    simpa [← mul_assoc] using m x⁻¹ h.2 _ hy
  let N := K.subgroupOf D
  have : N.Normal := Subgroup.normal_in_normalizer
  have nc : IsCompact (N : Set D) := by
    have e : Topology.IsClosedEmbedding D.subtype :=
      Topology.IsClosedEmbedding.subtypeVal (D.isClosed_of_isOpen d)
    exact e.isCompact_preimage k
  refine ⟨D,d,N,this,nc,?_,QuotientGroup.mk '' (D.subtype ⁻¹' W),?_,?_⟩
  · unfold N
    rw [Subgroup.map_subgroupOf_eq_of_le (show K ≤ D from Subgroup.le_normalizer)]
    exact b
  · apply (QuotientGroup.isOpenMap_coe (N:=N) _ (w.preimage
      (show Continuous D.subtype from continuous_subtype_val))).mem_nhds
    exact ⟨1,z rfl,rfl⟩
  intro x hx
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  apply (QuotientGroup.eq_one_iff y).mpr
  change D.subtype y ∈ K
  apply t
  intro n
  obtain ⟨v,hv,eq⟩ := hx n
  rw [← QuotientGroup.mk_zpow] at eq
  have i : D.subtype (v⁻¹ * y^n) ∈ K := (QuotientGroup.eq (s:=N) (a:=v) (b:=y^n)).mp eq
  have q : D.subtype v * D.subtype (v⁻¹*y^n) ∈ O :=
    (l (show (D.subtype v,D.subtype (v⁻¹*y^n)) ∈ W ×ˢ T from ⟨hv,r i⟩)).2
  rwa [← map_mul,mul_inv_cancel_left,map_zpow] at q
end Gleason
