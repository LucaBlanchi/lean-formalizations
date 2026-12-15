module

public import Matrices.LocalOrderBound
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Int.Basic
public import Matrices.PrescribedModel
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.GroupTheory.IndexNSmul

@[expose] public section


namespace Matrices.LocalOrder.PowerOrder
noncomputable section

open Module

variable {k : ℕ} {O : Type} [CommRing O] [IsDomain O] [CharZero O]
  [Module.Free ℤ O] [Module.Finite ℤ O]

/-- Supply the order from a primitive integral generator. -/
def ofIntegral {θ : O} (hθ : IsIntegral ℤ θ) (hk : (minpoly ℤ θ).natDegree = k+1)
    (hd : finrank ℤ O = k+1) : PowerOrder O k := by
  let R := Algebra.adjoin ℤ ({θ} : Set O)
  let pb := Algebra.adjoin.powerBasis' hθ
  let e : Fin pb.dim ≃ Fin (k+1) := finCongr hk
  let b : Basis (Fin (k+1)) ℤ R := pb.basis.reindex e
  have hh : finrank ℤ R.toSubmodule = finrank ℤ O := by
    change finrank ℤ R = _
    rw [finrank_eq_card_basis b,Fintype.card_fin,hd]
  let : Finite (O ⧸ R.toSubmodule) := R.toSubmodule.finiteQuotientOfFreeOfRankEq hh
  refine ⟨θ,R.toSubmodule,b,?_,?_,(Nat.card_pos (α := O ⧸ R.toSubmodule)).ne'⟩
  · intro i
    change (b i).val = θ^i.val
    rw [show b = pb.basis.reindex e from rfl,Basis.reindex_apply,pb.basis_eq_pow]
    simp only [pb,Algebra.adjoin.powerBasis'_gen,Subalgebra.coe_pow]
    rfl
  · intro x hx
    exact R.mul_mem (Algebra.subset_adjoin (Set.mem_singleton θ)) hx

@[simp] theorem ofIntegral_R {θ : O} (hθ : IsIntegral ℤ θ) (hk : (minpoly ℤ θ).natDegree = k+1)
    (hd : finrank ℤ O = k+1) :
    (ofIntegral hθ hk hd).R = (Algebra.adjoin ℤ ({θ} : Set O)).toSubmodule := rfl

end
end Matrices.LocalOrder.PowerOrder


namespace Matrices.Prescribed
noncomputable section

open NumberField Module Polynomial

theorem field_order_index {K : Type} [Field K] [NumberField K] (x : 𝓞 K) :
    (Algebra.adjoin ℤ ({algebraMap (𝓞 K) K x} : Set K)).toSubmodule.toAddSubgroup.relIndex
        (integralClosure ℤ K).toSubmodule.toAddSubgroup =
      (Algebra.adjoin ℤ ({x} : Set (𝓞 K))).toSubmodule.toAddSubgroup.index := by
  let f := IsScalarTower.toAlgHom ℤ (𝓞 K) K
  let R := Algebra.adjoin ℤ ({x} : Set (𝓞 K))
  let g := f.toLinearMap.toAddMonoidHom
  have he : R.toSubmodule.toAddSubgroup.map g =
      (Algebra.adjoin ℤ ({algebraMap (𝓞 K) K x} : Set K)).toSubmodule.toAddSubgroup := by
    change R.toSubmodule.toAddSubgroup.map g =
      (Algebra.adjoin ℤ ({f x} : Set K)).toSubmodule.toAddSubgroup
    rw [← AlgHom.map_adjoin_singleton]
    rfl
  have ht : (⊤ : AddSubgroup (𝓞 K)).map g =
      (integralClosure ℤ K).toSubmodule.toAddSubgroup := by
    ext z
    constructor
    · rintro ⟨y,_,rfl⟩
      exact y.property
    · intro hz
      exact ⟨⟨z,hz⟩,AddSubgroup.mem_top _,rfl⟩
  have hi : Function.Injective g := fun _ _ h => Subtype.ext h
  rw [← he,← ht,AddSubgroup.relIndex_map_map_of_injective _ _ hi,AddSubgroup.relIndex_top_right]

theorem root_integral {p : ℚ[X]} (h : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p) :
    IsIntegral ℤ (AdjoinRoot.root p) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,?_⟩
  rw [← Polynomial.aeval_def,← aeval_map_algebraMap ℚ]
  change aeval (AdjoinRoot.root p) (f.map (Int.castRingHom ℚ)) = 0
  rw [he,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

end
end Matrices.Prescribed


namespace Matrices.Prescribed
noncomputable section

open NumberField Module Matrix

/-- Discriminant of any full-rank additive lattice of algebraic integers. -/
theorem sublattice_discr {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : finrank ℤ (𝓞 K) = d) {R : Submodule ℤ (𝓞 K)} (c : Basis (Fin d) ℤ R) :
    Algebra.discr ℚ (fun i => algebraMap (𝓞 K) K (c i).val) =
      (R.toAddSubgroup.index : ℚ)^2 * (NumberField.discr K : ℚ) := by
  classical
  let e := Fintype.equivFinOfCardEq (α := Free.ChooseBasisIndex ℤ (𝓞 K))
    ((finrank_eq_card_basis (RingOfIntegers.basis K)).symm.trans hd)
  let b := (RingOfIntegers.basis K).reindex e
  let b' := (integralBasis K).reindex e
  let v := fun i => algebraMap (𝓞 K) K (c i).val
  let M := b.toMatrix (fun i => (c i).val)
  have he : b'.toMatrix v = (algebraMap ℤ ℚ).mapMatrix M := by
    ext i j
    change b'.toMatrix v i j = algebraMap ℤ ℚ (M i j)
    simp only [v,b',M,b,Basis.toMatrix_apply,Basis.repr_reindex_apply,
      integralBasis_repr_apply]
  have hi : R.toAddSubgroup.index = M.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det b _ c,Basis.det_apply]
  have hh : Algebra.discr ℚ b' = (NumberField.discr K : ℚ) := by
    rw [coe_discr]
    unfold b'
    rw [Basis.coe_reindex,Algebra.discr_reindex]
  change Algebra.discr ℚ v = _
  rw [← b'.toMatrix_map_vecMul v,Algebra.discr_of_matrix_vecMul,hh,hi,he,← RingHom.map_det]
  have hm : ((M.det.natAbs:ℕ) : ℚ)^2 = (algebraMap ℤ ℚ M.det)^2 := by
    simp [sq_abs]
  rw [hm]

end
end Matrices.Prescribed
