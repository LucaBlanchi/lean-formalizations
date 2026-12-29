module
public import Proofs.Trap
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}

omit [T2Space G] in theorem narrow {K : Set G} (k : IsCompact K) (ks : K⁻¹ = K) (ko : 1 ∈ K)
    (u : IsOpen U) (s : K ⊆ U) :
    ∃ V : Set G, Window V ∧ K ⊆ V ∧ closure V ⊆ U := by
  obtain ⟨W,o,b,c,d⟩ := exists_open_between_and_isCompact_closure k u s
  have t : K ⊆ W ∩ W⁻¹ := fun x hx => ⟨b hx,b (show x ∈ K⁻¹ by rwa [ks])⟩
  exact ⟨_,⟨o.inter o.inv,by simp [inter_comm],t ko,d.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)⟩,t,(closure_mono inter_subset_left).trans c⟩

omit [T2Space G] in theorem shrink (u : U ∈ 𝓝 (1:G)) : ∃ V : Set G, Window V ∧ closure V ⊆ U := by
  obtain ⟨V,o,_,c⟩ := narrow (K:={(1:G)}) isCompact_singleton (by simp) rfl
    isOpen_interior (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr u))
  exact ⟨V,o,c.trans interior_subset⟩

omit [LocallyCompactSpace G] [T2Space G] in
theorem triple {C B : Set G} (c : IsCompact C) (b : IsClosed B)
    (d : Disjoint (C^3) B) :
    ∃ W, IsOpen W ∧ C ⊆ W ∧ Disjoint (W^3) B := by
  let f (z : G × G × G) := z.1 * (z.2.1 * z.2.2)
  have hc : Continuous f := by unfold f; fun_prop
  have p (C : Set G) : C^3 = C*(C*C) := by rw [← sq,← pow_succ']
  have s : C ×ˢ (C ×ˢ C) ⊆ f ⁻¹' Bᶜ := by
    rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩
    rw [p] at d
    exact disjoint_left.mp d (Set.mul_mem_mul hx (Set.mul_mem_mul hy hz))
  obtain ⟨a,v,oa,ov,sa,sv,h⟩ := generalized_tube_lemma c (c.prod c) (b.isOpen_compl.preimage hc) s
  obtain ⟨u,w,ou,ow,su,sw,m⟩ := generalized_tube_lemma c c ov sv
  refine ⟨a ∩ (u ∩ w),oa.inter (ou.inter ow),fun x hx => ⟨sa hx,su hx,sw hx⟩,?_⟩
  rw [p]
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
  exact h (show (x,y,z) ∈ a ×ˢ v from ⟨hx.1,m ⟨hy.2.1,hz.2.2⟩⟩)

def cage (V : Set G) := {x | ∀ k : ℤ, x^k ∈ V}
section
omit [LocallyCompactSpace G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
theorem cage_one (o : 1 ∈ U) : 1 ∈ cage U := fun k => by simpa using o
theorem cage_inv {x : G} (h : x ∈ cage U) : x⁻¹ ∈ cage U := fun k => by
  simpa only [inv_zpow,zpow_neg] using h (-k)
theorem cage_sub : cage U ⊆ U := fun x hx => by simpa using hx 1
theorem cage_symm : cage (U ∩ U⁻¹) = cage U := by
  ext x
  exact ⟨fun h k => (h k).1,fun h k => ⟨h k,by simpa only [Set.mem_inv,zpow_neg] using h (-k)⟩⟩

theorem reverse_pow (s : ∀ x ∈ Q, x⁻¹ ∈ Q) {x : G} {n : ℕ} (h : x ∈ Q^n) : x⁻¹ ∈ Q^n := by
  induction n generalizing x with
  | zero => simp at h; simp [h]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    rw [pow_succ',mul_inv_rev]
    exact Set.mul_mem_mul (s b hb) (ih ha)

theorem exhaust (j : ∀ x ∈ Q, x⁻¹ ∈ Q) (b : ∀ n : ℕ, Q^n ⊆ U) :
    (Subgroup.closure Q : Set G) ⊆ U := by
  intro x hx
  suffices ∃ n : ℕ, x ∈ Q^n by obtain ⟨n,h⟩ := this; exact b n h
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact ⟨1,by simpa⟩
  | one => exact ⟨0,by simp⟩
  | mul x y _ _ u v =>
    obtain ⟨n,f⟩ := u
    obtain ⟨m,g⟩ := v
    exact ⟨n+m,by rw [pow_add]; exact Set.mul_mem_mul f g⟩
  | inv y _ u =>
    obtain ⟨n,f⟩ := u
    exact ⟨n,reverse_pow j f⟩
end
end Gleason
