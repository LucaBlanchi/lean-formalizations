module

public import Proofs.Geo.Enlarge

/-! Choosing an entry of largest norm clears its row and column over the integers. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

def clear (D : Matrix I J ℚ_[p]) (i : I) (j : J) : Matrix I J ℚ_[p] :=
  Matrix.of fun x y => D x y - (D x j / D i j) * D i y

omit [Fintype I] [Fintype J] in
lemma clear_row (D : Matrix I J ℚ_[p]) (i : I) (j : J) (e : D i j ≠ 0) (y : J) :
    clear D i j i y = 0 := by simp [clear,e]

lemma restore (D : Matrix I J ℚ_[p]) (i : I) (j : J) (e : D i j ≠ 0)
    (w : ∀ x y, ‖D x y‖ ≤ ‖D i j‖) {z : L → ℚ_[p]} (s : Smith (clear D i j) z) :
    Smith D (Sum.elim (fun _ : Unit => D i j) z) := by
  let u := fun x => D x j / D i j
  let v := fun y => D i y / D i j
  let U : Matrix I I ℚ_[p] := Matrix.of fun x y => if y = i then u x else 0
  let V : Matrix J J ℚ_[p] := Matrix.of fun x y => if x = j then v y else 0
  let A := 1 - U
  let B := 1 - V
  have E := norm_pos_iff.mpr e
  have hu (x) : ‖u x‖ ≤ 1 := by unfold u;rw [norm_div];exact (div_le_one E).mpr (w _ _)
  have hv (y) : ‖v y‖ ≤ 1 := by unfold v;rw [norm_div];exact (div_le_one E).mpr (w _ _)
  have hU : Small U := by
    intro x y
    simp only [U,of_apply];split
    · exact hu x
    simp
  have hV : Small V := by
    intro x y
    simp only [V,of_apply];split
    · exact hv y
    simp
  have a : A * D = clear D i j := by
    rw [show A = 1 - U from rfl,Matrix.sub_mul,Matrix.one_mul]
    ext x y
    simp [U,mul_apply,ite_mul,clear,u]
  have b : D * B = clear D i j := by
    rw [show B = 1 - V from rfl,Matrix.mul_sub,Matrix.mul_one]
    ext x y
    simp [V,mul_apply,mul_ite,clear,v]
    ring
  have f (x : I) : (A * D) x j = 0 := by
    rw [a];simp [clear,e]
  refine enlarge s i j A B (small_one.sub hU) (small_one.sub hV) ?_ f
    (by intro y;rw [b];exact clear_row _ _ _ e _) u v hu hv ?_
  · rw [show B = 1 - V from rfl,Matrix.mul_sub,Matrix.mul_one]
    have t : A * D * V = 0 := by
      ext x y
      rw [mul_apply];simp [V,mul_ite,f]
    rw [t,sub_zero,a]
  intro x y
  simp [u,v,clear,mul_div_cancel₀ _ e]

end Spectrum

end CapVolume
