module

public import Matrices.PrescribedCoordinates
public import Matrices.PrescribedProfile
public import Mathlib.Algebra.Module.Projective

@[expose] public section

/-! Lifts of the primary layers, with an explicit triangularity criterion. -/
namespace Matrices.Prescribed
open Polynomial Module LinearMap Submodule
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem column_section (F : Module.End K V) (j : ℕ) :
    ∃ D : columnLayer F j →ₗ[K] V, ∀ x, (F^j) (D x) = x.val := by
  let L := columnMap F j
  let e := (LinearEquiv.ofEq _ _ (show LinearMap.range L = columnLayer F j from
    range_domRestrict _ _))
  obtain ⟨s,hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (by rintro ⟨_,x,rfl⟩;exact ⟨x,rfl⟩))
  refine ⟨(ker (F^(j+1))).subtype ∘ₗ s ∘ₗ e.symm.toLinearMap,fun x => ?_⟩
  exact congrArg Subtype.val (congrArg e (LinearMap.congr_fun hs (e.symm x)) |>.trans
    (e.apply_symm_apply x))

def columnLift (F : Module.End K V) (j : ℕ) := (column_section F j).choose

theorem columnLift_apply (F : Module.End K V) (j : ℕ) (x : columnLayer F j) :
    (F^j) (columnLift F j x) = x.val := (column_section F j).choose_spec x

theorem columnLift_mem (F : Module.End K V) (j : ℕ) (x : columnLayer F j) :
    columnLift F j x ∈ ker (F^(j+1)) := by
  rw [mem_ker,pow_succ',Module.End.mul_apply,columnLift_apply]
  exact (show columnLayer F j ≤ ker F by rw [columnLayer_eq]; exact inf_le_left) x.property

theorem columnLift_span (F : Module.End K V) (j : ℕ) :
    ker (F^(j+1)) = ker (F^j) ⊔ LinearMap.range (columnLift F j) := by
  refine le_antisymm ?_ (sup_le (by rw [pow_succ'];exact ker_le_ker_comp _ _)
    (LinearMap.range_le_iff_comap.mpr ?_))
  · intro x hx
    let y : columnLayer F j := ⟨(F^j) x,x,hx,rfl⟩
    exact mem_sup.mpr ⟨x - columnLift F j y, by rw [mem_ker,map_sub,columnLift_apply];exact sub_self _,
      _, ⟨y,rfl⟩,sub_add_cancel _ _⟩
  · apply top_unique
    intro x _
    exact columnLift_mem F j x

theorem columnLift_triangular (A : Module.End K V) (p : K[X]) (j : ℕ)
    (x : columnLayer (aeval A p) j) :
    A (columnLift (aeval A p) j x) -
      columnLift (aeval A p) j (A.restrict (columnLayer_invariant A p j) x) ∈
        ker (aeval A p ^ j) := by
  have h : Commute (aeval A p) A := by
    change aeval A p * A = A * aeval A p
    simpa only [map_mul,aeval_X] using congrArg (aeval A) (mul_comm p X)
  rw [mem_ker,map_sub,columnLift_apply,← Module.End.mul_apply,(h.pow_left j).eq,
    Module.End.mul_apply,columnLift_apply]
  exact sub_self _

end
end Matrices.Prescribed
