module
public import Proofs.LimitExit
public import Proofs.Separate
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}

theorem barrier (H : Subgroup G) (c : IsCompact (H : Set G)) {x : G}
    (hx : x ∈ H) (ne : x ≠ 1) :
    ∃ O, Window O ∧ x ∉ closure O ∧
      ∀ g ∈ H, (∀ k : ℕ, g^k ∈ (closure O)^3) → g ∈ O := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp c
  obtain ⟨C,B,K,cc,cb,o,s,m,d,e,j,_⟩ :=
    separate (show (⟨x,hx⟩ : H) ≠ 1 from fun eq => ne (congrArg Subtype.val eq))
  have p := cc.image (show Continuous H.subtype from continuous_subtype_val)
  have q := cb.image (show Continuous H.subtype from continuous_subtype_val)
  have r : Disjoint ((H.subtype '' C)^3) (H.subtype '' B) := by
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ,sq] at d ⊢
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩ ⟨w,hw,eq⟩
    have t : w = a*b*z := Subtype.ext eq
    exact disjoint_left.mp d (Set.mul_mem_mul (Set.mul_mem_mul ha hb) hz) (t ▸ hw)
  obtain ⟨W,w,y,l⟩ := triple p q.isClosed r
  have js : (H.subtype '' C)⁻¹ = H.subtype '' C := by
    have t : (H.subtype '' C)⁻¹ ⊆ H.subtype '' C := by
      rintro g ⟨a,ha,hg⟩
      exact ⟨a⁻¹,show a ∈ C⁻¹ by rwa [s],by rw [map_inv,hg,inv_inv]⟩
    exact Subset.antisymm t (fun g hg => show g⁻¹ ∈ H.subtype '' C from t (show g⁻¹ ∈ (H.subtype '' C)⁻¹ by
      simpa using hg))
  have a : H.subtype '' C ⊆ W ∩ {x}ᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨y ⟨z,hz,rfl⟩,fun eq => m ((show z = ⟨x,hx⟩ from Subtype.ext eq) ▸ hz)⟩
  obtain ⟨O,u,v,b⟩ := narrow p js ⟨1,o,rfl⟩ (w.inter isClosed_singleton.isOpen_compl) a
  refine ⟨O,u,fun h => (b h).2 rfl,?_⟩
  intro g hg h
  by_cases z : (⟨g,hg⟩ : H) ∈ K
  · exact v ⟨_,j z,rfl⟩
  obtain ⟨k,hk⟩ := e _ z
  exact False.elim (disjoint_left.mp l (Set.pow_subset_pow_left (b.trans inter_subset_left) (h k))
    ⟨_,hk,map_pow H.subtype _ k⟩)
end Gleason
