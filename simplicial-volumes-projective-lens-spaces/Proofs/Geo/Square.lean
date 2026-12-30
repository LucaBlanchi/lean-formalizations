module

public import Proofs.Geo.Minor

/-! Choosing independent rows together with a nonsingular column restriction. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


open Matrix Module
variable {J G : Type} {s : ℕ}

variable [Fintype J] [Fintype G]

lemma independent_rows (M : Matrix J G ℚ) :
    ∃ a : Fin M.rank → J, Function.Injective a ∧
      Submodule.span ℚ (Set.range (M.row ∘ a)) = Submodule.span ℚ (Set.range M.row) ∧
      LinearIndependent ℚ (M.row ∘ a) := by
  obtain ⟨T,a,ia,h,t⟩ := exists_linearIndependent' ℚ M.row
  have := Finite.of_injective a ia
  let := Fintype.ofFinite T
  have q : Fintype.card T = M.rank := by
    have e : LinearIndependent ℚ (M.submatrix a id).row := t
    rw [←e.rank_matrix,rank_eq_finrank_span_row,rank_eq_finrank_span_row M]
    exact congrArg (fun S : Submodule ℚ (G → ℚ) => finrank ℚ S) h
  let e := (Fintype.equivFinOfCardEq q).symm
  refine ⟨a ∘ e,ia.comp e.injective,?_,t.comp _ e.injective⟩
  rw [←Function.comp_assoc,e.surjective.range_comp,h]

lemma square_rows (M : Matrix J G ℚ) :
    ∃ (a : Fin M.rank → J) (c : Fin M.rank → G), Function.Injective c ∧
      Submodule.span ℚ (Set.range (M.row ∘ a)) = Submodule.span ℚ (Set.range M.row) ∧
      (M.submatrix a c).det ≠ 0 := by
  obtain ⟨a,_,h,t⟩ := independent_rows M
  let B := M.submatrix a id
  have q : Bᵀ.rank = M.rank := by
    rw [rank_transpose,LinearIndependent.rank_matrix (show LinearIndependent ℚ B.row from t),
      Fintype.card_fin]
  have z := independent_rows Bᵀ
  rw [q] at z
  obtain ⟨c,ic,_,li⟩ := z
  refine ⟨a,c,ic,h,?_⟩
  have l : LinearIndependent ℚ (M.submatrix a c).col := li
  intro e
  obtain ⟨v,f,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  exact f (Matrix.mulVec_injective_iff.mpr l (k.trans (Matrix.mulVec_zero _).symm))

def rational (M : Matrix J G ℤ) : Matrix J G ℚ := M.map Int.cast

lemma square_integral (M : Matrix J G ℤ) :
    ∃ (a : Fin (rational M).rank → J) (c : Fin (rational M).rank → G), Function.Injective c ∧
      Submodule.span ℚ (Set.range ((rational M).row ∘ a)) =
        Submodule.span ℚ (Set.range (rational M).row) ∧ (M.submatrix a c).det ≠ 0 := by
  obtain ⟨a,c,i,h,t⟩ := square_rows (rational M)
  refine ⟨a,c,i,h,fun e => t ?_⟩
  have f := congrArg (Int.castRingHom ℚ) e
  rw [RingHom.map_det,map_zero] at f
  exact f

end CyclicBar.Geo
