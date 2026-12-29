module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section
noncomputable section
namespace TwoProfiles
open Matrix Module Polynomial Classical
variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]

theorem extract (A : Matrix I J K) :
    ∃ r : Fin A.rank → I, (A.submatrix r id).rank = A.rank := by
  obtain ⟨s,t,sp,li⟩ := exists_linearIndependent K (Set.range A.row)
  have fs : s.Finite := (Set.finite_range _).subset t
  let _ := fs.fintype
  have hc : Fintype.card s = A.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp li,Set.finrank,
      (show Set.range (Subtype.val : s → J → K) = s by ext; simp),sp,rank_eq_finrank_span_row]
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose r hr using fun i : s => t i.property
  refine ⟨r ∘ e,?_⟩
  have eq : (A.submatrix (r ∘ e) id).row = (Subtype.val : s → J → K) ∘ e := by
    funext j
    exact hr (e j)
  have hi : LinearIndependent K (A.submatrix (r ∘ e) id).row := eq.symm ▸ li.comp e e.injective
  simpa using hi.rank_matrix

theorem minor (A : Matrix I J K) :
    ∃ (r : Fin A.rank → I) (c : Fin A.rank → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r,hr⟩ := extract A
  have eq : (A.submatrix r id)ᵀ.rank = A.rank := by rw [rank_transpose,hr]
  have z : ∃ c : Fin A.rank → J, ((A.submatrix r id)ᵀ.submatrix c id).rank = A.rank :=
    by have u := extract (A.submatrix r id)ᵀ; rw [eq] at u; exact u
  obtain ⟨c,hc⟩ := z
  have h : (A.submatrix r c).rank = A.rank := by
    rw [← rank_transpose]; exact hc
  refine ⟨r,c,?_⟩
  have hl : LinearIndependent K (A.submatrix r c).row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← rank_eq_finrank_span_row,h,Fintype.card_fin]
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hl)).ne_zero

abbrev F := ZMod 2
variable [Algebra F K]

def pencil (A B : Matrix I J F) (a : K) : Matrix I J K :=
  Matrix.of fun i j => a*algebraMap F K (A i j)+algebraMap F K (B i j)

theorem det_test [DecidableEq I] (A B : Matrix I I F) (a : K)
    (h : Fintype.card I < (minpoly F a).natDegree) :
    (pencil A B a).det = 0 ↔
      ((X : F[X]) • A.map C + B.map C : Matrix I I F[X]).det = 0 := by
  let M := ((X : F[X]) • A.map C + B.map C : Matrix I I F[X])
  have e : (aeval a).mapMatrix M = pencil A B a := by
    ext i j
    simp [M,pencil]; exact mul_comm _ _
  rw [← e,← AlgHom.map_det]
  refine ⟨fun z => ?_,fun z => by rw [show M.det=0 from z,map_zero]⟩
  by_contra hn
  have hd := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F a hn z)
  exact h.not_ge (hd.trans (natDegree_det_X_add_C_le _ _))

theorem pencil_le (A B : Matrix I J F) (a b : K)
    (ha : Fintype.card J < (minpoly F a).natDegree)
    (hb : Fintype.card J < (minpoly F b).natDegree) :
    (pencil A B a).rank ≤ (pencil A B b).rank := by
  obtain ⟨r,c,h⟩ := minor (pencil A B a)
  have l := (pencil A B a).rank_le_card_width
  have t : ((pencil A B b).submatrix r c).det ≠ 0 := by
    intro w
    apply h
    exact (det_test (A.submatrix r c) (B.submatrix r c) a (by simpa using l.trans_lt ha)).mpr
      ((det_test _ _ b (by simpa using l.trans_lt hb)).mp w)
  have m := rank_submatrix_le (pencil A B b) r c
  rw [rank_of_det_ne_zero t,Fintype.card_fin] at m
  exact m
theorem generic_le (A B : Matrix I J F) (a b : K)
    (hb : Fintype.card I < (minpoly F b).natDegree) :
    (pencil A B a).rank ≤ (pencil A B b).rank := by
  obtain ⟨r,c,h⟩ := minor (pencil A B a)
  have l := (pencil A B a).rank_le_card_height
  have t : ((pencil A B b).submatrix r c).det ≠ 0 := by
    intro w
    have e := (det_test (A.submatrix r c) (B.submatrix r c) b
      (by simpa using l.trans_lt hb)).mp w
    apply h
    let M := ((Polynomial.X : Polynomial F) • (A.submatrix r c).map Polynomial.C +
      (B.submatrix r c).map Polynomial.C : Matrix _ _ (Polynomial F))
    have ev : (Polynomial.aeval a).mapMatrix M = (pencil A B a).submatrix r c := by
      ext i j
      change Polynomial.aeval a (Polynomial.X * Polynomial.C (A (r i) (c j)) + Polynomial.C (B (r i) (c j))) = a * algebraMap F K (A (r i) (c j)) + algebraMap F K (B (r i) (c j))
      simp;exact mul_comm _ _
    rw [← ev,← AlgHom.map_det,show M.det=0 from e,map_zero]
  have z := rank_submatrix_le (pencil A B b) r c
  rw [rank_of_det_ne_zero t,Fintype.card_fin] at z
  exact z

end TwoProfiles
