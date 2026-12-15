module

public import Matrices.PrescribedFlag

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Module LinearMap Submodule Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {n r : ℕ} (F : Factors n r) (A : Mat n)

def support (m : Fin r → ℕ) : Submodule ℚ (F.layers A) where
  carrier := {x | ∀ i (j : Fin n),m i ≤ j.val → x i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {x y} hx hy i j h => by rw [Pi.add_apply,Pi.add_apply,hx i j h,hy i j h,zero_add]
  smul_mem' := fun c x hx i j h => by rw [Pi.smul_apply,Pi.smul_apply,hx i j h,smul_zero]

theorem support_image (m : Fin r → ℕ) (hm : ∀ i,m i ≤ n) :
    (F.support A m).map (F.assemble A) = F.flag A m := by
  apply le_antisymm
  · rw [flag_eq]
    rintro _ ⟨x,hx,rfl⟩
    change (∑ i : Fin r,∑ j : Fin n,columnLift (aeval A.toLin' (F.p i)) j.val (x i j)) ∈ _
    refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ fun j _ => ?_)
    by_cases hj : m i ≤ j.val
    · rw [hx i j hj,map_zero]; exact Submodule.zero_mem _
    apply Submodule.mem_iSup_of_mem i
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show j.val+1 ≤ m i by omega)
    rw [hd,add_comm,pow_add,mem_ker,Module.End.mul_apply,
      mem_ker.mp (columnLift_mem _ _ _),map_zero]
  apply F.flag_le A m hm
  intro i j hj x
  refine ⟨_,?_, F.assemble_single A i j x⟩
  intro i' j' h
  by_cases hi : i' = i
  · subst i'
    rw [Pi.single_eq_same,Pi.single_eq_of_ne (show j' ≠ j from fun hh => (not_lt.mpr h) (hh.symm ▸ hj))]
  rw [Pi.single_eq_of_ne hi]
  rfl

theorem flag_support_iff (ha : A.charpoly = F.poly) (m : Fin r → ℕ) (hm : ∀ i,m i ≤ n)
    (x : F.layers A) :
    F.assemble A x ∈ F.flag A m ↔ ∀ i (j : Fin n),m i ≤ j.val → x i j = 0 := by
  rw [← support_image F A m hm]
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,h⟩
  obtain rfl := (F.assemble_bijective A ha).1 h
  exact hy

end
end Matrices.Prescribed.Factors
