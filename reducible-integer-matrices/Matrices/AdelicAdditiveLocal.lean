module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

namespace Matrices
open Matrix
noncomputable section

variable {R : Type*} [CommRing R] {n : ℕ}

def additiveDiag (u : Fin n → Rˣ) : GL (Fin n) R where
  val := diagonal fun i => (u i).val
  inv := diagonal fun i => (u i).inv
  val_inv := by simp [diagonal_mul_diagonal]
  inv_val := by simp [diagonal_mul_diagonal]

def additiveShear (i j : Fin n) (hij : i ≠ j) (c : R) : GL (Fin n) R where
  val := transvection i j c
  inv := transvection i j (-c)
  val_inv := by simp [transvection_mul_transvection_same i j hij]
  inv_val := by simp [transvection_mul_transvection_same i j hij]

theorem additiveShear_map {F : Type*} [CommRing F] (f : R →+* F)
    (i j : Fin n) (hij : i ≠ j) (c : R) :
    (additiveShear i j hij c).val.map f = transvection i j (f c) := by
  ext a b
  simp [additiveShear,transvection,Matrix.one_apply,single_apply,apply_ite f]

theorem additiveDiag_map {F : Type*} [CommRing F] (f : R →+* F)
    (u : Fin n → Rˣ) :
    (additiveDiag u).val.map f = diagonal (fun i => f (u i).val) := by
  ext a b
  simp [additiveDiag,diagonal_apply,apply_ite f]

theorem additiveLocal_lift {F : Type*} [Field F] (f : R →+* F)
    (S : Subgroup (GL (Fin n) R))
    (hdiag : ∀ d : Fin n → F, (∀ i, d i ≠ 0) →
      ∃ u : Fin n → Rˣ, (∀ i, f (u i).val = d i) ∧ additiveDiag u ∈ S)
    (hshear : ∀ i j : Fin n, ∀ hij : i ≠ j, ∀ t : F,
      ∃ c : R, f c = t ∧ additiveShear i j hij c ∈ S)
    (M : Matrix (Fin n) (Fin n) F) (h : M.det ≠ 0) :
    ∃ g ∈ S, g.val.map f = M := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun N => ∃ g ∈ S, g.val.map f = N) M h ?_ ?_ ?_
  · intro d hd
    rw [det_diagonal,Finset.prod_ne_zero_iff] at hd
    obtain ⟨u,hu,hu'⟩ := hdiag d (fun i => hd i (Finset.mem_univ _))
    exact ⟨_,hu',(additiveDiag_map f u).trans (congrArg diagonal (funext hu))⟩
  · intro t
    obtain ⟨c,hc,hc'⟩ := hshear t.i t.j t.hij t.c
    exact ⟨_,hc',(additiveShear_map f _ _ _ c).trans (by rw [hc];rfl)⟩
  · rintro A B _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,S.mul_mem ha hb,map_mul f.mapMatrix a.val b.val⟩

end
end Matrices
