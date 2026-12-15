module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Group.Neighborhood

@[expose] public section

namespace Matrices
open Topology Units MulOpposite

variable {M N : Type*} [Monoid M] [Monoid N] [TopologicalSpace M] [TopologicalSpace N]

omit [TopologicalSpace M] [TopologicalSpace N] in
theorem units_map_range (f : M →* N) (hf : Function.Injective f) :
    Set.range (Units.map f) = ((MonoidHom.mrange f).units : Set Nˣ) := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.val,rfl⟩,⟨x.inv,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have hab : a*b=1 := hf (by rw [map_mul,ha,hb,map_one]; exact u.val_inv)
    have hba : b*a=1 := hf (by rw [map_mul,hb,ha,map_one]; exact u.inv_val)
    exact ⟨⟨a,b,hab,hba⟩,Units.ext ha⟩

/-- The open counterpart of Mathlib's closed-embedding lemma for units. -/
theorem openEmbedding_units_map {f : M →* N} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (Units.map f) := by
  have he : IsEmbedding (Units.map f) := by
    apply (Units.isEmbedding_embedProduct (M := N)).of_comp_iff.mp
    exact (hf.isEmbedding.prodMap ((opHomeomorph.isEmbedding).comp
      (hf.isEmbedding.comp (opHomeomorph.symm.isEmbedding)))).comp isEmbedding_embedProduct
  refine ⟨he,?_⟩
  rw [units_map_range f hf.injective]
  exact Submonoid.isOpen_units (show IsOpen ((MonoidHom.mrange f : Submonoid N) : Set N) from hf.isOpen_range)

end Matrices
