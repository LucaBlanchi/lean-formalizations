module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Matrices.Quartic
open Polynomial Matrix Finset
noncomputable section

theorem poly_det_dvd {n : ℕ} (x : Fin n → ℤ) (F : Fin n → ℤ[X]) :
    (vandermonde x).det ∣ (Matrix.of fun i j => (F j).eval (x i)).det := by
  let q := ∏ i, (X-C (x i))
  have hm : q.Monic := monic_prod_X_sub_C x univ
  have hn : q.degree ≤ ↑n := degree_le_natDegree.trans_eq (by simp only [q,natDegree_finsetProd_X_sub_C_eq_card,card_univ,Fintype.card_fin])
  have he (i) : q.eval (x i) = 0 := by
    unfold q
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  let A := Matrix.of fun (k j : Fin n) => (F j %ₘ q).coeff k
  have h : (Matrix.of fun i j => (F j).eval (x i)) = vandermonde x * A := by
    ext i j
    have hh : (F j %ₘ q).eval (x i) = (F j).eval (x i) :=
      eval₂_modByMonic_eq_self_of_root (f := RingHom.id ℤ) (q := q) (x := x i) (he i)
    rw [of_apply,← hh,← sum_modByMonic_coeff hm hn,eval_finsetSum,mul_apply]
    apply sum_congr rfl
    intro k _
    rw [eval_monomial,vandermonde_apply,mul_comm]
    rfl
  rw [h,det_mul]
  exact dvd_mul_right _ _

theorem residue_det_dvd {n : ℕ} (x : Fin n → ℤ) (p x₀ : ℤ)
    (hx : ∀ i, p ∣ x i-x₀) :
    p^(∑ i : Fin n, i.val) ∣ (vandermonde x).det := by
  choose z hz using hx
  rw [← det_vandermonde_sub x x₀]
  have h : (vandermonde fun i => x i-x₀) =
      Matrix.of (fun i (j : Fin n) => p^j.val * vandermonde z i j) := by
    ext i j
    rw [of_apply,vandermonde_apply,vandermonde_apply,hz,mul_pow]
  rw [h,det_mul_row (fun j : Fin n => p^j.val),prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

theorem transfer_det_dvd {n : ℕ} {m : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, (m:ℤ) ∣ A i j - B i j) (hb : (m:ℤ) ∣ B.det) : (m:ℤ) ∣ A.det := by
  let f := Int.castRingHom (ZMod m)
  have he : A.map f = B.map f := by
    ext i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (h i j)).symm
  have he' : (A.det : ZMod m) = (B.det : ZMod m) := by
    change f A.det = f B.det
    rw [RingHom.map_det,RingHom.map_det]
    exact congrArg Matrix.det he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd A.det m).mp
    (he'.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd B.det m).mpr hb))

end
end Matrices.Quartic
