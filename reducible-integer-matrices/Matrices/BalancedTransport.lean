module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Matrices.BalancedEntryCover
public import Matrices.ProductEntryBound
public import Matrices.UnitInverse

@[expose] public section

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n : ℕ}

theorem right_frob_le {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, |B i j| ≤ 2) :
    frob (A * B) ≤ (2 * (n:ℝ)^2) * frob A := by
  have hp := frob_nonneg A
  have hh := frob_le_of_entries (by positivity)
    (product_entry_bound A B (frob_nonneg A) (by norm_num) (frob_entry A) hB)
  simp only [Fintype.card_fin, ← pow_two, Real.sqrt_sq (Nat.cast_nonneg n)] at hh
  exact hh.trans (le_of_eq (by ring))

theorem balanced_change_bound (γ : GL (Fin n) ℤ)
    (G Q R : Matrix (Fin n) (Fin n) ℝ)
    (hg : G * (integralGLMap _ γ).val = Q * R)
    (hq : Qᵀ*Q = 1) (hr : IsUnit R.det)
    (hb : ∀ i j, |G i j| ≤ 2) (M : Matrix (Fin n) (Fin n) ℝ) :
    let T := qrUpper (integralGLMap _ γ).val
    frob (T*M*T⁻¹) ≤ 2*(n:ℝ)^2 * frob ((integralGLMap _ γ).val * M * R⁻¹) := by
  intro T
  have hi : R⁻¹ * Qᵀ * G = (integralGLMap _ γ).val⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc,hg,Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ,hq,
      Matrix.one_mul, Matrix.nonsing_inv_mul R hr]
  have he : frob ((integralGLMap _ γ).val*M*(integralGLMap _ γ).val⁻¹) = frob (T*M*T⁻¹) := by
    obtain ⟨P,hP,h⟩ := integral_qr_decomp γ
    change (integralGLMap _ γ).val = P * T at h
    rw [h,conjugate_frob_left_orthogonal _ _ hP]
  rw [← he,← hi,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact (right_frob_le hb).trans (by rw [frob_orthogonal_right _ hq])

theorem balanced_changed_cover (l : Fin n → Fin 2) (hl : Monotone l)
    (γ : GL (Fin n) ℤ) (G Q R : Matrix (Fin n) (Fin n) ℝ)
    (hg : G * (integralGLMap _ γ).val = Q * R)
    (hq : Qᵀ*Q = 1) (hr : IsUnit R.det) (hR : R.IsUpperTriangular)
    (hg' : ∀ i j, |G i j| ≤ 2)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ga : ∀ i j, l j = 0 → |(integralGLMap _ γ).val i j| ≤ A)
    (sb : ∀ i j, l j = 0 → |R⁻¹ i j| ≤ B)
    (sc : ∀ i j, l i ≠ 0 → |R⁻¹ i j| ≤ C)
    (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l))
    (he : e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
      (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin) :
    ∀ x, ∃ z ∈ entryLattice e, ‖x - z‖ ≤ 2*(n:ℝ)^2 * (n * (n * (n*A*B) + n*C)) := by
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hr).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  let T := qrUpper (integralGLMap _ γ).val
  have hT : T.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hu : IsUnit T.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp ((integral_qr_det γ) ▸ one_ne_zero))
  let : Invertible T := (T.isUnit_iff_isUnit_det.mpr hu).invertible
  have ht : T⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hT
  have hg₁ : (integralGLMap _ γ).val * (γ⁻¹).val.map (Int.castRingHom ℝ) = 1 := by
    change (integralGLMap _ γ).val * (integralGLMap _ (γ⁻¹)).val = 1
    rw [map_inv,Units.mul_inv]
  intro x
  let y := e.symm x
  let X := entryMat l (fun i => y i)
  have hx (i j) (h : l j < l i) : X i j = 0 := by simp [X,entryMat,h.not_ge]
  obtain ⟨Z,hz,hh⟩ := balanced_rounding l _ R R⁻¹ (γ⁻¹).val hg₁
    (Matrix.mul_nonsing_inv R hr) (Matrix.nonsing_inv_mul R hr)
    (fun _ _ h => hR (hl.reflect_lt h)) (fun _ _ h => hs (hl.reflect_lt h))
    ha hb hc ga sb sc X hx
  let z : FlagEntry l → ℤ := fun i => Z i.val.1 i.val.2
  refine ⟨e (intPoint z),(mem_entryLattice e).mpr ⟨z,rfl⟩,?_⟩
  have hex : x - e (intPoint z) = e (y - intPoint z) := by simp [y]
  rw [hex]
  change ‖e.toLinearMap (y - intPoint z)‖ ≤ _
  rw [he]
  change ‖WithLp.toLp 2 (flagEntryTransport l T T⁻¹ *ᵥ fun a => (y - intPoint z) a)‖ ≤ _
  rw [← entryMat_norm,entryMat_transport l hl hT ht]
  have hmat : entryMat l (fun a => (y - intPoint z) a) = X - Z.map (Int.castRingHom ℝ) := by
    ext i j
    rcases le_or_gt (l i) (l j) with h|h
    · simp [X,entryMat,h,intPoint,z]
    · simp [X,entryMat,h.not_ge,hz i j h]
  rw [hmat]
  exact (balanced_change_bound γ G Q R hg hq hr hg' _).trans (mul_le_mul_of_nonneg_left hh (by positivity))

end
end Matrices

namespace Matrices
open Matrix
variable {n : ℕ}

theorem diagonal_block_inverse_bound {l : Fin n → Fin 2} (hl : Monotone l)
    {R S : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hS : S.IsUpperTriangular) (hdiag : ∀ i, 0 < R i i)
    (habs : ∀ i j, l i = l j → |R i j| ≤ R i i) (hinv : R*S = 1)
    (i j : Fin n) (h : l i = l j) :
    |S i j| * R j j ≤ (n + 1 : ℝ)^n := by
  suffices aux : ∀ d : ℕ, ∀ a : Fin n, n ≤ a.val + d → l a = l j →
      |S a j| * R j j ≤ (n + 1 : ℝ)^d from aux n i (by omega) h
  intro d
  induction d with
  | zero => intro a ha; omega
  | succ d ih =>
    intro a ha haj
    let s := (Finset.univ : Finset (Fin n)).erase a
    have hterm : ∀ b ∈ s, |R a b * S b j| * R j j ≤ R a a * (n + 1 : ℝ)^d := by
      intro b hb
      have hne := (Finset.mem_erase.mp hb).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hR hlt, zero_mul, abs_zero,zero_mul]
        exact mul_nonneg (hdiag a).le (by positivity)
      by_cases hj : b ≤ j
      · have hb' : l b = l j := le_antisymm (hl hj) (by rw [← haj]; exact hl hgt.le)
        rw [abs_mul,mul_assoc]
        exact mul_le_mul (habs a b (haj.trans hb'.symm)) (ih b (by omega) hb')
          (mul_nonneg (abs_nonneg _) (hdiag j).le) (hdiag a).le
      · rw [hS (lt_of_not_ge hj),mul_zero,abs_zero,zero_mul]
        exact mul_nonneg (hdiag a).le (by positivity)
    have hsum : |∑ b ∈ s, R a b * S b j| * R j j ≤ (n : ℝ) * (R a a * (n + 1 : ℝ)^d) := by
      refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hdiag j).le).trans ?_
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hdiag a).le (by positivity))
      have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
      exact_mod_cast hs
    have heq : R a a * S a j + ∑ b ∈ s, R a b * S b j = (1 : Matrix (Fin n) (Fin n) ℝ) a j := by
      rw [← hinv,Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hone : |(1 : Matrix (Fin n) (Fin n) ℝ) a j| * R j j ≤ R a a := by
      rw [Matrix.one_apply]
      split
      · subst j; simp
      · simpa using (hdiag a).le
    apply (mul_le_mul_iff_right₀ (hdiag a)).mp
    rw [← mul_assoc,← abs_of_pos (hdiag a),← abs_mul,eq_sub_of_add_eq heq,pow_succ]
    rw [abs_of_pos (hdiag a)]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (hdiag j).le).trans ?_
    rw [add_mul]
    have hpow : R a a ≤ R a a * (n+1 : ℝ)^d :=
      le_mul_of_one_le_right (hdiag a).le (one_le_pow₀ (by simp))
    linarith

end Matrices
