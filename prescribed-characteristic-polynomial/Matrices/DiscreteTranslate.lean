module

public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section


namespace Matrices

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ]

theorem exists_open_inv_mul_discrete :
    ∃ Ω : Set G, IsOpen Ω ∧ 1 ∈ Ω ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, x⁻¹ * y ∈ Γ → x⁻¹ * y = 1 := by
  obtain ⟨W, ho, hw⟩ := (isOpen_induced_iff (f := ((↑) : Γ → G))).mp
    (isOpen_discrete ({1} : Set Γ))
  have h1 : (1 : G) ∈ W := by
    change (1 : Γ) ∈ ((↑) : Γ → G) ⁻¹' W
    rw [hw]; rfl
  have hc : Continuous (fun p : G × G => p.1⁻¹ * p.2) := continuous_fst.inv.mul continuous_snd
  obtain ⟨U, V, hu, hu1, hv, hv1, hs⟩ := mem_nhds_prod_iff'.mp
    ((ho.preimage hc).mem_nhds (show ((1,1) : G × G) ∈ _ by simpa using h1))
  refine ⟨U ∩ V, hu.inter hv, ⟨hu1,hv1⟩, ?_⟩
  intro x hx y hy hxy
  have hn : (⟨x⁻¹ * y,hxy⟩ : Γ) ∈ ((↑) : Γ → G) ⁻¹' W := hs (a := (x,y)) ⟨hx.1,hy.2⟩
  rw [hw, Set.mem_singleton_iff] at hn
  exact congrArg (fun g : Γ => (g : G)) hn

/-- Right translates of a sufficiently small identity neighbourhood are disjoint. -/
theorem exists_open_disjoint_right_translates :
    ∃ Ω : Set G, IsOpen Ω ∧ 1 ∈ Ω ∧
      Pairwise (fun g h : Γ => Disjoint ((· * (g : G)) '' Ω) ((· * (h : G)) '' Ω)) := by
  obtain ⟨Ω, ho, h1, hs⟩ := exists_open_inv_mul_discrete Γ
  refine ⟨Ω,ho,h1,?_⟩
  intro g h hne
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  change y * (h : G) = x * (g : G) at he
  have heq : x⁻¹ * y = (g : G) * (h : G)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, he, inv_mul_cancel_left]
  have hm : x⁻¹ * y ∈ Γ := heq.symm ▸ Γ.mul_mem g.property (Γ.inv_mem h.property)
  have he' := hs x hx y hy hm
  rw [heq, mul_inv_eq_one] at he'
  exact hne (Subtype.ext he')

end Matrices
