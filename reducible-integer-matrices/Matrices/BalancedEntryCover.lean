module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Positivity
public import Matrices.CoverSuccessive
public import Matrices.FlagEntryCell
public import Matrices.FrobCube

@[expose] public section

namespace Matrices
open Matrix Finset
noncomputable section
variable {n : ℕ}

def matrixFloor (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ⌊A i j⌋

theorem floor_residual (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |(A - (matrixFloor A).map (Int.castRingHom ℝ)) i j| ≤ 1 := by
  simp only [Matrix.sub_apply,Matrix.map_apply,Int.coe_castRingHom,matrixFloor,Matrix.of_apply]
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (A i j)]

theorem product_entry_le {A B : Matrix (Fin n) (Fin n) ℝ} {M : ℝ} (i j : Fin n)
    (h : ∀ k, |A i k * B k j| ≤ M) :
    |(A*B) i j| ≤ n*M := by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k _ => h k)).trans ?_)
  simp

theorem balanced_rounding (l : Fin n → Fin 2)
    (G R S : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin n) ℤ)
    (hG : G * V.map (Int.castRingHom ℝ) = 1) (hR : R*S = 1) (hS : S*R = 1)
    (hr : ∀ i j, l j < l i → R i j = 0)
    (hs : ∀ i j, l j < l i → S i j = 0)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ga : ∀ i j, l j = 0 → |G i j| ≤ A)
    (sb : ∀ i j, l j = 0 → |S i j| ≤ B)
    (sc : ∀ i j, l i ≠ 0 → |S i j| ≤ C)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : ∀ i j, l j < l i → X i j = 0) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, (∀ i j, l j < l i → Z i j = 0) ∧
      frob (G * (X-Z.map (Int.castRingHom ℝ)) * S) ≤
        (n:ℝ) * (n * (n*A*B) + n*C) := by
  let E := X - (matrixFloor X).map (Int.castRingHom ℝ)
  let D := G * E * S
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if l j = 0 then D i j else 0
  let Y := G * E - F * R
  have he (i j) (h : l j < l i) : E i j = 0 := by simp [E,matrixFloor,hX _ _ h]
  have hy (i j) (h : l j = 0) : Y i j = 0 := by
    have hh : (F * R) i j = (D * R) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      by_cases hk : l k = 0
      · simp [F,hk]
      · rw [hr k j (by omega),mul_zero,mul_zero]
    rw [show Y = G*E-F*R from rfl,Matrix.sub_apply,hh]
    simp [D,Matrix.mul_assoc,hS]
  have hN (i j) (h : l j = 0) : matrixFloor Y i j = 0 := by simp [matrixFloor,hy i j h]
  refine ⟨matrixFloor X + V * matrixFloor Y,?_,?_⟩
  · intro i j h
    have hj : l j = 0 := by omega
    rw [Matrix.add_apply,Matrix.mul_apply]
    simp [matrixFloor,hX i j h,hy _ _ hj]
  have hh : G * (X - (matrixFloor X + V * matrixFloor Y).map (Int.castRingHom ℝ)) * S =
      F + (Y - (matrixFloor Y).map (Int.castRingHom ℝ)) * S := by
    rw [Matrix.map_add,Matrix.map_mul,← sub_sub,← show E = X - (matrixFloor X).map (Int.castRingHom ℝ) from rfl,
      Matrix.mul_sub,← Matrix.mul_assoc,hG,Matrix.one_mul]
    unfold Y
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc F,hR,Matrix.mul_one]
    abel
    exact map_add (Int.castRingHom ℝ)
  rw [hh]
  have hg (i j) (hj : l j = 0) : |(G*E) i j| ≤ n*A := by
    apply product_entry_le
    intro k
    by_cases hk : l k = 0
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (floor_residual X k j)).trans (ga _ _ hk)
    · rw [he k j (by omega),mul_zero,abs_zero]; exact ha
  have hf (i j) : |F i j| ≤ n * (n*A*B) := by
    by_cases hj : l j = 0
    · simp only [F,Matrix.of_apply,hj,ite_true]
      apply product_entry_le
      intro k
      by_cases hk : l k = 0
      · rw [abs_mul]
        exact mul_le_mul (hg i k hk) (sb k j hj) (abs_nonneg _) (by positivity)
      · rw [hs k j (by omega),mul_zero,abs_zero]; positivity
    · simp only [F,Matrix.of_apply,hj,ite_false,abs_zero]; positivity
  have hh' (i j) : |((Y - (matrixFloor Y).map (Int.castRingHom ℝ))*S) i j| ≤ n*C := by
    apply product_entry_le
    intro k
    by_cases hk : l k = 0
    · simpa [hy i k hk,hN i k hk] using hc
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (floor_residual Y i k)).trans (sc k _ hk)
  have hz := frob_le_of_entries (A := F + (Y - (matrixFloor Y).map (Int.castRingHom ℝ))*S)
    (show 0 ≤ (n:ℝ) * (n*A*B) + n*C by positivity) (by
      intro i j
      rw [Matrix.add_apply]
      exact (abs_add_le _ _).trans (add_le_add (hf i j) (hh' i j)))
  simpa only [Fintype.card_fin,← sq,Real.sqrt_sq (Nat.cast_nonneg _)] using hz

end
end Matrices

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n : ℕ}

theorem balanced_entry_cover (l : Fin n → Fin 2) (hl : Monotone l)
    (γ : GL (Fin n) ℤ) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ga : ∀ i j, l j = 0 → |(integralGLMap _ γ).val i j| ≤ A)
    (sb : ∀ i j, l j = 0 → |(qrUpper (integralGLMap _ γ).val)⁻¹ i j| ≤ B)
    (sc : ∀ i j, l i ≠ 0 → |(qrUpper (integralGLMap _ γ).val)⁻¹ i j| ≤ C)
    (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l))
    (he : e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
      (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin) :
    ∀ x, ∃ z ∈ entryLattice e, ‖x - z‖ ≤ (n:ℝ) * (n * (n*A*B) + n*C) := by
  let G := (integralGLMap _ γ).val
  let R := qrUpper G
  have hR : R.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp ((integral_qr_det γ) ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hu).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have hg : G * (γ⁻¹).val.map (Int.castRingHom ℝ) = 1 := by
    change (integralGLMap _ γ).val * (integralGLMap _ (γ⁻¹)).val = 1
    rw [map_inv,Units.mul_inv]
  intro x
  let y := e.symm x
  let X := entryMat l (fun i => y i)
  have hx (i j) (h : l j < l i) : X i j = 0 := by simp [X,entryMat,h.not_ge]
  obtain ⟨Z,hz,hh⟩ := balanced_rounding l G R R⁻¹ (γ⁻¹).val hg
    (Matrix.mul_nonsing_inv R hu) (Matrix.nonsing_inv_mul R hu)
    (fun _ _ h => hR (hl.reflect_lt h)) (fun _ _ h => hs (hl.reflect_lt h))
    ha hb hc ga sb sc X hx
  let z : FlagEntry l → ℤ := fun i => Z i.val.1 i.val.2
  refine ⟨e (intPoint z),(mem_entryLattice e).mpr ⟨z,rfl⟩,?_⟩
  have hex : x - e (intPoint z) = e (y - intPoint z) := by simp [y]
  rw [hex]
  change ‖e.toLinearMap (y - intPoint z)‖ ≤ _
  rw [he]
  change ‖WithLp.toLp 2 (flagEntryTransport l R R⁻¹ *ᵥ fun a => (y - intPoint z) a)‖ ≤ _
  rw [← entryMat_norm,entryMat_transport l hl hR hs]
  have hmat : entryMat l (fun a => (y - intPoint z) a) = X - Z.map (Int.castRingHom ℝ) := by
    ext i j
    rcases le_or_gt (l i) (l j) with h|h
    · simp [X,entryMat,h,intPoint,z]
    · simp [X,entryMat,h.not_ge,hz i j h]
  rw [hmat]
  obtain ⟨Q,hQ,h⟩ := integral_qr_decomp γ
  change G = Q * R at h
  rw [h,Matrix.mul_assoc,Matrix.mul_assoc,frob_orthogonal_left _ hQ,← Matrix.mul_assoc] at hh
  exact hh

end
end Matrices
