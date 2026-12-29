module
public import Proofs.Hierarchy.Binary
public import Mathlib.FieldTheory.PrimitiveElement
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra


def Primitive (a : K) := ∀ x : K, x ≠ 0 → ∃ n : ℕ, a^n = x

theorem primitive (K : Type) [Field K] [Fintype K] :
    ∃ a : K, a ≠ 0 ∧ Primitive a := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨g,g.ne_zero,fun x hx => ?_⟩
  obtain ⟨n,e⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx))
  dsimp only at e
  exact ⟨n,by rw [← Units.val_pow_eq_pow_val,e]; rfl⟩

open IntermediateField
theorem Primitive.degree {a : K} (h : Primitive a) :
    (minpoly F a).natDegree = Module.finrank F K := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq F a).mp
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem _
  obtain ⟨n,rfl⟩ := h x hx
  exact pow_mem (mem_adjoin_simple_self F a) _

end TwoProfiles
