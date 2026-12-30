module

public import Proofs.FreeFamily
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public noncomputable section

namespace ProfiniteFibres.Affine
open Classical

open Matrix Arithmetic

def unitVec (i : Fin 2) : Plane := if i = 0 then basis 1 0 else basis 0 1

def rep (A : MulAut Plane) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (fun i j => (A (unitVec j)).toAdd i)

lemma rep_action (A : MulAut Plane) (x : Plane) :
    rep A *ᵥ x.toAdd = (A x).toAdd := by
  have he : x = basis 1 0 ^ x.toAdd 0 * basis 0 1 ^ x.toAdd 1 := by
    apply Multiplicative.toAdd.injective
    funext j; fin_cases j <;> simp [basis]
  funext i
  rw [show A x = A _ * A _ from (congrArg A he).trans (map_mul A _ _),map_zpow,map_zpow]
  simp [mulVec,rep,dotProduct,Fin.sum_univ_two,unitVec,mul_comm,add_comm]

lemma rep_one : rep 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rep,unitVec,basis]

lemma rep_mul (A B : MulAut Plane) : rep (A*B) = rep A * rep B := by
  ext i j
  exact congrFun (rep_action A (B (unitVec j))).symm i

lemma rep_injective : Function.Injective rep := by
  intro A B he
  ext x
  apply Multiplicative.toAdd.injective
  rw [← rep_action,he,rep_action]

lemma rep_det (A : MulAut Plane) (h : ∀ x y, area (A x) (A y) = area x y) :
    (rep A).det = 1 := by
  have he := h (basis 1 0) (basis 0 1)
  simp [area,basis] at he
  simpa [det_fin_two,rep,unitVec,basis,mul_comm] using he

lemma sigma_injective (n : ℕ) : Function.Injective (Line.sigma n) := by
  intro a b h
  apply Line.image_faithful n
  apply congrArg Line.P
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun ℚ (Fin 2)).ext
  intro i
  rw [← inc_basis]
  exact (Line.compatibility a _).trans (by rw [h]; exact (Line.compatibility b _).symm)

lemma faithful (Y : Type) [Finite Y] :
    ∃ σ : Base Y →* MulAut Plane, Function.Injective σ ∧ Special σ := by
  let _ := Fintype.ofFinite (Y ⊕ Y)
  let n := Fintype.card (Y ⊕ Y)
  let g : Y ⊕ Y → Option (Fin n) := some ∘ Fintype.equivFin _
  have hg : Function.Injective g := fun _ _ h => (Fintype.equivFin _).injective (Option.some.inj h)
  let t := (FreeGroup.map g).comp (free_equiv Y).toMonoidHom
  have ht : Function.Injective t := (FreeGroup.map_injective hg).comp (free_equiv Y).injective
  exact ⟨(Line.sigma n).comp t,(sigma_injective n).comp ht,fun w => Line.special _ (t w)⟩

end ProfiniteFibres.Affine
