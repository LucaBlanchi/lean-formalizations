module

public import Matrices.OrbitSectionTopology
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

namespace Matrices
open Set MeasureTheory Filter
noncomputable section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

 theorem discrete_subgroup_local (Γ : Subgroup H) [DiscreteTopology Γ] (x : H) :
    ∃ U : Set H, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ g : Γ, g • y ∈ U → g = 1 := by
  have hΓ : IsDiscrete (Γ : Set H) := isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨V,hV,_,hsmall⟩ := hΓ.exists_nhds_eq_one_of_image_mulLeft_inter_nonempty Γ
  obtain ⟨U,hUV,hU,h1⟩ := mem_nhds_iff.mp hV
  refine ⟨(fun z : H => z * x) '' U,(Homeomorph.mulRight x).isOpenMap _ hU,
    ⟨1,h1,one_mul x⟩,?_⟩
  rintro y ⟨u,hu,rfl⟩ g ⟨v,hv,hvEq⟩
  apply Subtype.ext
  apply hsmall g g.property
  refine ⟨g.val * u,⟨u,hUV hu,rfl⟩,?_⟩
  have he : v = g.val * u := mul_right_cancel (show v * x = (g.val * u) * x from by
    change v * x = g.val * (u * x) at hvEq
    simpa only [mul_assoc] using hvEq)
  exact he ▸ hUV hv

 theorem discrete_subgroup_domain [LindelofSpace H] [MeasurableSpace H] [BorelSpace H]
    (Γ : Subgroup H) [DiscreteTopology Γ] [Countable Γ] (μ : Measure H) :
    ∃ D : Set H, MeasurableSet D ∧ IsFundamentalDomain Γ D μ :=
  exists_measurable_fundamental_domain (discrete_subgroup_local Γ) μ

end
end Matrices
