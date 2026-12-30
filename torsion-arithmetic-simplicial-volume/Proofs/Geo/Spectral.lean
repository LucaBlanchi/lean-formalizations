module

public import Proofs.Geo.Triangular

/-! Diagonal presentations of rectangular p-adic matrices by integral row and column maps. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

def Small (D : Matrix I J ℚ_[p]) := ∀ i j, ‖D i j‖ ≤ 1

omit [Fintype I] [Fintype L] in
lemma Small.mul {F : Matrix I J ℚ_[p]} {G : Matrix J L ℚ_[p]} (h : Small F) (e : Small G) :
    Small (F * G) := by
  intro i j
  rw [mul_apply]
  apply norm_sum_max _ _ zero_le_one
  intro k _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h _ _)).trans (e _ _)

omit [Fintype I] [Fintype J] in
lemma Small.sub {F G : Matrix I J ℚ_[p]} (h : Small F) (e : Small G) : Small (F-G) := by
  intro i j
  rw [Matrix.sub_apply,sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le (h _ _) (by rw [norm_neg];exact e _ _))

omit [Fintype I] in
lemma small_one [DecidableEq I] : Small (1 : Matrix I I ℚ_[p]) := by
  intro i j
  rw [one_apply]
  split <;> simp

/-- A stable diagonal form using integral row and column maps in both directions. -/
def Smith (D : Matrix I J ℚ_[p]) (z : L → ℚ_[p]) :=
  (∃ (U : Matrix L I ℚ_[p]) (V : Matrix J L ℚ_[p]), Small U ∧ Small V ∧
    ∀ i j, (U * D * V) i j = if i = j then z i else 0) ∧
  (∃ (W : Matrix I L ℚ_[p]) (T : Matrix L J ℚ_[p]), Small W ∧ Small T ∧
    ∀ i j, D i j = ∑ a, W i a * (z a * T a j))

lemma Smith.extract {D : Matrix I J ℚ_[p]} {z : L → ℚ_[p]} (u : Smith D z) [DecidableEq L] :
    ∃ (U : Matrix L I ℚ_[p]) (V : Matrix J L ℚ_[p]), Small U ∧ Small V ∧
      U * D * V = diagonal z := by
  obtain ⟨U,V,h,g,e⟩ := u.1
  refine ⟨U,V,h,g,?_⟩
  ext i j
  rw [e,diagonal_apply]
  split <;> simp_all

lemma Smith.assemble {D : Matrix I J ℚ_[p]} {z : L → ℚ_[p]} (u : Smith D z) [DecidableEq L] :
    ∃ (W : Matrix I L ℚ_[p]) (T : Matrix L J ℚ_[p]), Small W ∧ Small T ∧
      D = W * (diagonal z * T) := by
  obtain ⟨W,T,h,g,e⟩ := u.2
  refine ⟨W,T,h,g,?_⟩
  ext i j
  rw [e,mul_apply]
  simp only [diagonal_mul]

lemma compare {D : Matrix I J ℚ_[p]} {z : L → ℚ_[p]} (u : Smith D z)
    {K : Type*} [Fintype K] {w : K → ℚ_[p]} (v : Smith D w) :
    ∑ i, ‖z i‖ ≤ ∑ j, ‖w j‖ := by
  obtain ⟨U,V,h,g,e⟩ := u.extract
  obtain ⟨W,T,h',g',e'⟩ := v.assemble
  let F := U * W
  let G := T * V
  have t : F * (diagonal w * G) = diagonal z := by
    rw [←e,e']
    simp only [F,G,Matrix.mul_assoc]
  have s (i j : L) : matrixEval F Gᵀ w i j = (diagonal z) i j := by
    rw [←t,mul_apply]
    simp only [matrixEval,diagonal_mul,transpose_apply]
  have d := table_bound (p:=p) F Gᵀ w (fun _ => 0) (h.mul h') (fun _ _ => g'.mul g _ _)
    (fun i j _ q => by rw [s,diagonal_apply_ne _ q])
  simpa only [s,diagonal_apply_eq] using d

end Spectrum

end CapVolume
