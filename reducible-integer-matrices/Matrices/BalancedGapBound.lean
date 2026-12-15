module

public import Matrices.BalancedTransport

@[expose] public section

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n : ℕ}

theorem orthogonal_entry_abs_le {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ*Q = 1) (i j : Fin n) : |Q i j| ≤ 1 := by
  have hh : ∑ k, (Q k j)^2 = 1 := by
    simpa [Matrix.mul_apply,pow_two] using Matrix.ext_iff.mpr hq j j
  have h : (Q i j)^2 ≤ 1 := hh ▸ Finset.single_le_sum (f := fun k => (Q k j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rwa [sq_abs,one_pow])

def balancedCoverCost (n : ℕ) (U : ℝ) : ℝ :=
  2 * (n:ℝ)^2 * (n * (n * (n*(n*(n*2*(U:ℝ)))*((n+1:ℝ)^n*U)) + n*((n+1:ℝ)^n*U)))

theorem balancedCoverCost_pos (hn : 0 < n) {U : ℝ} (hu : 0 < U) :
    0 < balancedCoverCost n U := by unfold balancedCoverCost; positivity

theorem balanced_entry_radius (l : Fin n → Fin 2) (hl : Monotone l)
    (i₀ : Fin n) (hi₀ : l i₀ = 0)
    (γ : GL (Fin n) ℤ) (G Q R : Matrix (Fin n) (Fin n) ℝ)
    (hg : G * (integralGLMap _ γ).val = Q * R)
    (hq : Qᵀ*Q = 1) (hr : IsUnit R.det) (hR : R.IsUpperTriangular)
    (hg' : ∀ i j, |G i j| ≤ 2) (hg₁ : IsUnit G.det) (hg₂ : ∀ i j, |G⁻¹ i j| ≤ 2)
    {U H : ℝ} (hu : 0 < U) (hh : 1 ≤ H)
    (hd : ∀ i, 0 < R i i) (ha : ∀ i j, l i = l j → |R i j| ≤ R i i)
    (hgap : ∀ i j, l i = 0 → l j = 0 → R i i ≤ U * R j j)
    (hmin : ∀ j, l j ≠ 0 → 1 ≤ U * H * R j j)
    (e : EuclideanSpace ℝ (FlagEntry l) ≃L[ℝ] EuclideanSpace ℝ (FlagEntry l))
    (he : e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
      (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin) :
    ∀ x, ∃ z ∈ entryLattice e, ‖x - z‖ ≤ balancedCoverCost n U * H := by
  have hn := i₀.isLt
  have hp := hd i₀
  have hH := zero_lt_one.trans_le hh
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hr).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have inv := diagonal_block_inverse_bound hl hR hs hd ha (Matrix.mul_nonsing_inv R hr)
  have hq' := product_entry_bound G⁻¹ Q (by norm_num) zero_le_one hg₂ (orthogonal_entry_abs_le hq)
  simp only [Fintype.card_fin,mul_one] at hq'
  have hg₃ : (integralGLMap _ γ).val = G⁻¹ * Q * R := by
    rw [Matrix.mul_assoc,← hg,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hg₁,Matrix.one_mul]
  have ga (i j) (hj : l j = 0) : |(integralGLMap _ γ).val i j| ≤ n * ((n:ℝ)*2*(U*R i₀ i₀)) := by
    rw [hg₃]
    apply product_entry_le
    intro k
    by_cases hk : l k = 0
    · rw [abs_mul]
      exact mul_le_mul (hq' i k) ((ha k j (hk.trans hj.symm)).trans (hgap k i₀ hk hi₀))
        (abs_nonneg _) (by positivity)
    · rw [hR (hl.reflect_lt (show l j < l k by omega)),mul_zero,abs_zero]; positivity
  have sb (i j) (hj : l j = 0) : |R⁻¹ i j| ≤ (n+1:ℝ)^n*U/R i₀ i₀ := by
    by_cases hi : l i = 0
    · rw [le_div_iff₀ hp]
      refine (mul_le_mul_of_nonneg_left (hgap i₀ j hi₀ hj) (abs_nonneg _)).trans ?_
      rw [mul_comm U,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (inv _ _ (hi.trans hj.symm)) hu.le
    · rw [hs (hl.reflect_lt (show l j < l i by omega)),abs_zero]; positivity
  have sc (i j) (hi : l i ≠ 0) : |R⁻¹ i j| ≤ (n+1:ℝ)^n*U*H := by
    by_cases hj : l j = 0
    · rw [hs (hl.reflect_lt (show l j < l i by omega)),abs_zero]; positivity
    · have h := mul_le_mul_of_nonneg_left (hmin j hj) (abs_nonneg (R⁻¹ i j))
      rw [mul_one,mul_comm (U*H),← mul_assoc] at h
      rw [mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_right (inv i j (by omega)) (by positivity))
  intro x
  obtain ⟨z,hz,h⟩ := balanced_changed_cover l hl γ G Q R hg hq hr hR hg'
    (by positivity) (by positivity) (by positivity) ga sb sc e he x
  refine ⟨z,hz,h.trans ?_⟩
  let A := (n:ℝ)*(n*2*U)
  let B := (n+1:ℝ)^n*U
  have hh' : ↑n * (↑n * 2 * (U * R i₀ i₀)) * ((↑n + 1) ^ n * U / R i₀ i₀) = A * B := by
    unfold A B
    field_simp
  rw [mul_assoc (n:ℝ) _ (_ / R i₀ i₀),hh']
  unfold balancedCoverCost
  have h₀ : 0 ≤ (2:ℝ)*n^2*(n*(n*(n*A*B))) := by unfold A B; positivity
  have he' := le_mul_of_one_le_right h₀ hh
  unfold A B at *
  linarith

end
end Matrices

namespace Matrices
open Matrix Finset Real
noncomputable section
variable {n : ℕ}

theorem changed_qr_diag_le (γ : GL (Fin n) ℤ) (G Q R : Matrix (Fin n) (Fin n) ℝ)
    (hg : G * (integralGLMap _ γ).val = Q * R)
    (hq : Qᵀ*Q = 1) (hr : IsUnit R.det) (hR : R.IsUpperTriangular)
    (hg₁ : IsUnit G.det) (hg₂ : ∀ i j, |G⁻¹ i j| ≤ 2)
    (j : Fin n) : |qrUpper (integralGLMap _ γ).val j j| ≤
      (n:ℝ)^2*2 * |R j j| := by
  let T := qrUpper (integralGLMap _ γ).val
  obtain ⟨P,hP,h⟩ := integral_qr_decomp γ
  change (integralGLMap _ γ).val = P * T at h
  let L := Pᵀ * G⁻¹ * Q
  have he : T = L*R := by
    unfold L
    rw [Matrix.mul_assoc,← hg,Matrix.mul_assoc,← Matrix.mul_assoc G⁻¹,Matrix.nonsing_inv_mul _ hg₁,
      Matrix.one_mul,h,← Matrix.mul_assoc,hP,Matrix.one_mul]
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hr).invertible
  have hi : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  have ht : T.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hl : L.IsUpperTriangular := by
    have hh : L = T*R⁻¹ := by rw [he,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hr,Matrix.mul_one]
    rw [hh]
    intro i j hji
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    rcases lt_or_ge k i with hki|hki
    · rw [ht hki,zero_mul]
    · rw [hi (lt_of_lt_of_le hji hki),mul_zero]
  have hb : |L j j| ≤ (n:ℝ)^2*2 := by
    have hh := triple_entry_bound Pᵀ G⁻¹ Q zero_le_one (by norm_num) zero_le_one
      (fun i j => orthogonal_entry_abs_le hP j i) hg₂ (orthogonal_entry_abs_le hq) j j
    simpa [L] using hh
  change |T j j| ≤ _
  rw [he,Matrix.mul_apply,sum_eq_single_of_mem j (mem_univ _)]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  · intro k _ hkj
    rcases lt_or_gt_of_ne hkj with hlt|hlt
    · rw [hl hlt,zero_mul]
    · rw [hR hlt,mul_zero]

theorem trailing_diag_lower (l : Fin n → Fin 2) {k : ℕ}
    (hk : (univ.filter (fun i => l i ≠ 0)).card = k)
    (γ : GL (Fin n) ℤ) (G Q R : Matrix (Fin n) (Fin n) ℝ)
    (hg : G * (integralGLMap _ γ).val = Q * R)
    (hq : Qᵀ*Q = 1) (hr : IsUnit R.det) (hR : R.IsUpperTriangular)
    (hg₁ : IsUnit G.det) (hg₂ : ∀ i j, |G⁻¹ i j| ≤ 2)
    {H U : ℝ} (hh : 0 < H) (hu : 0 < U)
    (he : (∏ j with l j = 0, |qrUpper (integralGLMap _ γ).val j j|) = H^k)
    (hd : ∀ i, 0 < R i i)
    (hgap : ∀ i j, l i ≠ 0 → l j ≠ 0 → R i i ≤ U * R j j) :
    ∀ j, l j ≠ 0 → 1 ≤ ((n:ℝ)^2*2*U)*H*R j j := by
  intro j hj
  let T := qrUpper (integralGLMap _ γ).val
  have ht : T.IsUpperTriangular := fun {_ _} h => qrR_upper _ h
  have hp := integral_qr_det γ
  change |T.det| = 1 at hp
  rw [det_of_isUpperTriangular ht,abs_prod,← prod_filter_mul_prod_filter_not univ
    (fun i => l i = 0)] at hp
  have hd' : ∀ i ∈ univ.filter (fun i => l i ≠ 0), |T i i| ≤ (n:ℝ)^2*2*(U*R j j) := by
    intro i hi
    have hh' := changed_qr_diag_le γ G Q R hg hq hr hR hg₁ hg₂ i
    rw [abs_of_pos (hd i)] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left (hgap i j (mem_filter.mp hi).2 hj) (by positivity))
  have hs := prod_le_prod₀ (fun _ _ => abs_nonneg _) hd'
  rw [prod_const,hk] at hs
  have hk' : 0 < k := hk ▸ card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have h₁ := mul_le_mul_of_nonneg_left hs (pow_nonneg hh.le k)
  rw [← mul_pow] at h₁
  have h₂ : (1:ℝ) ≤ (H*((n:ℝ)^2*2*(U*R j j)))^k := by
    calc
      _ = _ := hp.symm
      _ ≤ _ := by rw [he]; exact h₁
  have hw : 1 ≤ H * ((n:ℝ)^2*2*(U*R j j)) := by
    by_contra! h
    have hj' := hd j
    exact h₂.not_gt (pow_lt_one₀ (by positivity) h hk'.ne')
  linarith

end
end Matrices
