module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section


/-! Integral bases adapted to submodules with free quotient. -/
namespace Matrices
open Module
noncomputable section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (L : Submodule R M)
    [Free R (M ⧸ L)]

theorem exists_section : ∃ s : (M ⧸ L) →ₗ[R] M, L.mkQ ∘ₗ s = LinearMap.id :=
  L.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr L.mkQ_surjective)

def liftQ := (exists_section L).choose

private theorem mkQ_liftQ (x : M ⧸ L) : L.mkQ (liftQ L x) = x :=
  LinearMap.congr_fun (exists_section L).choose_spec x

def splitEquiv : M ≃ₗ[R] L × (M ⧸ L) :=
  LinearEquiv.symm
    { L.subtype.coprod (liftQ L) with
      invFun := fun x => (⟨x - liftQ L (L.mkQ x), by
        rw [← Submodule.Quotient.mk_eq_zero]
        change L.mkQ (x - liftQ L (L.mkQ x)) = 0
        rw [map_sub, mkQ_liftQ, sub_self]⟩, L.mkQ x)
      left_inv := by
        rintro ⟨x,y⟩
        have h : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero L).mpr x.property
        have he : L.mkQ ((x : M) + liftQ L y) = y := by
          rw [map_add, h, mkQ_liftQ, zero_add]
        apply Prod.ext
        · apply Subtype.ext
          change (x : M) + liftQ L y - liftQ L (L.mkQ ((x : M) + liftQ L y)) = x
          rw [he, add_sub_cancel_right]
        · exact he
      right_inv := by
        intro x
        simp [LinearMap.coprod_apply] }

@[simp] theorem splitEquiv_subtype (x : L) : splitEquiv L x = (x, 0) := by
  apply (splitEquiv L).eq_symm_apply.mp
  change (x : M) = (x : M) + liftQ L 0
  simp

@[simp] theorem splitEquiv_snd (x : M) : (splitEquiv L x).2 = L.mkQ x := rfl

variable {ι κ : Type*} (b : Basis ι R L) (c : Basis κ R (M ⧸ L))

def splitBasis : Basis (ι ⊕ κ) R M :=
  (b.prod c).map (splitEquiv L).symm

@[simp] theorem splitBasis_inl (i : ι) : splitBasis L b c (.inl i) = b i := by
  apply (splitEquiv L).injective
  simp [splitBasis]

@[simp] theorem mkQ_splitBasis_inr (j : κ) : L.mkQ (splitBasis L b c (.inr j)) = c j := by
  rw [← splitEquiv_snd]
  simp [splitBasis]

end
end Matrices
