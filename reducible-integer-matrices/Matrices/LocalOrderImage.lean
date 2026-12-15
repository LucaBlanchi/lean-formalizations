module

public import Matrices.LocalOrderColumns
public import Matrices.LocalOrderGenerators

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

variable {a k d : ℕ} {O : Type} [CommRing O]

def vectorBasis {V : Type} [AddCommGroup V] (b : Basis (Fin k) ℤ V) :
    Basis (Fin a × Fin k) ℤ (Fin a → V) :=
  Basis.ofEquivFun {
    toFun := fun x i => b.equivFun (x i.1) i.2
    invFun := fun z i => b.equivFun.symm fun j => z (i,j)
    left_inv := fun x => by ext i; simp
    right_inv := fun z => by ext i; exact congrFun (b.equivFun.apply_symm_apply (fun j => z (i.1,j))) i.2
    map_add' := fun x y => by ext i; simp
    map_smul' := fun x y => by ext i; simp }

theorem vectorBasis_apply {V : Type} [AddCommGroup V] (b : Basis (Fin k) ℤ V)
    (i : Fin a) (j : Fin k) :
    vectorBasis b (i,j) = Pi.single i (b j) := by
  apply (vectorBasis b).equivFun.injective
  unfold vectorBasis
  rw [Basis.equivFun_ofEquivFun]
  ext ⟨l,t⟩
  rw [Basis.coe_ofEquivFun,LinearEquiv.apply_symm_apply]
  change (Pi.single (i,j) 1 : Fin a × Fin k → ℤ) (l,t) = b.equivFun ((Pi.single i (b j) : Fin a → V) l) t
  by_cases h : l = i
  · subst l; simp [Pi.single_apply,eq_comm]
  · simp [h]

def entryInclusion (R : Submodule ℤ O) : (Fin a → R) →ₗ[ℤ] (Fin a → O) :=
  LinearMap.pi (fun i => R.subtype.comp (LinearMap.proj i))

def orderMap (R : Submodule ℤ O) (g : Fin a → Fin a → O) :
    (Fin a → R) →ₗ[ℤ] (Fin a → O) := (columns g).comp (entryInclusion R)

theorem entryInclusion_index (R : Submodule ℤ O) :
    (entryInclusion (a := a) R).range.toAddSubgroup.index = R.toAddSubgroup.index ^ a := by
  have he : (entryInclusion (a := a) R).range.toAddSubgroup =
      AddSubgroup.pi Set.univ (fun _ : Fin a => R.toAddSubgroup) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩ i _
      exact (y i).property
    · intro h
      exact ⟨fun i => ⟨x i,h i (Set.mem_univ _)⟩,rfl⟩
  rw [he,AddSubgroup.index_pi]
  simp

theorem orderMap_index (R : Submodule ℤ O) (c : Basis (Fin d) ℤ (Fin a → O))
    (g : Fin a → Fin a → O) (h : LinearMap.det (columns g) ≠ 0) :
    Function.Injective (orderMap R g) ∧
    (orderMap R g).range.toAddSubgroup.index =
      R.toAddSubgroup.index ^ a * (LinearMap.det (columns g)).natAbs := by
  let : Module.Free ℤ (Fin a → O) := Module.Free.of_basis c
  let : Module.Finite ℤ (Fin a → O) := Module.Finite.of_basis c
  have hf : Function.Injective (columns g) := by
    rw [← LinearMap.ker_eq_bot]
    exact not_ne_iff.mp (fun h' => h (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h'))
  constructor
  · exact hf.comp (show Function.Injective (entryInclusion (a := a) R)
      from fun _ _ he => funext fun i => Subtype.ext (congrFun he i))
  · have he : (orderMap R g).range.toAddSubgroup =
        (entryInclusion R).range.toAddSubgroup.map (columns g).toAddMonoidHom := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨entryInclusion R y,⟨y,rfl⟩,rfl⟩
      · rintro ⟨_,⟨y,rfl⟩,rfl⟩
        exact ⟨y,rfl⟩
    rw [he,AddSubgroup.index_map_of_injective _ (f := (columns g).toAddMonoidHom) hf,
      entryInclusion_index]
    rw [← LinearMap.det_toMatrix c]
    exact congrArg (_ * ·) (range_index c c (columns g) hf)

end
end Matrices.LocalOrder
