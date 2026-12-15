module

public import Matrices.FlagEntry
public import Matrices.FlagDimRank

@[expose] public section


namespace Matrices
open Matrix Finset
noncomputable section
variable {n r : ℕ}

@[to_additive flagEntry_sum]
theorem flagEntry_product (l : Fin n → Fin r) {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    (∏ a : FlagEntry l, f a.val.1 a.val.2) =
    ∏ i, ∏ j with i ≤ j, ∏ u with l u = i, ∏ v with l v = j, f u v := by
  rw [← prod_subtype (p := fun p : Fin n × Fin n => l p.1 ≤ l p.2)
    (univ.filter (fun p => l p.1 ≤ l p.2)) (by simp) (fun p => f p.1 p.2),
    prod_filter, Fintype.prod_prod_type, ← prod_fiberwise univ l]
  apply prod_congr rfl
  intro i _
  conv_rhs => rw [prod_comm]
  apply prod_congr rfl
  intro u hu
  rw [← prod_fiberwise univ l]
  conv_rhs => rw [prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases h : i ≤ j
  · rw [ite_eq_left h]
    apply prod_congr rfl
    intro v hv
    rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2, ite_eq_left h]
  · rw [ite_eq_right h]
    exact prod_eq_one fun v hv => ite_eq_right (by rwa [(mem_filter.mp hu).2, (mem_filter.mp hv).2])

theorem flagEntry_card {l : Fin n → Fin r} {m : Fin r → ℕ}
    (hm : ∀ i, (univ.filter (fun u => l u = i)).card = m i) :
    Fintype.card (FlagEntry l) = (∑ i, m i)^2 - ∑ a : UpperPair r, m a.val.1 * m a.val.2 := by
  have he := flagEntry_sum l (fun _ _ => (1:ℕ))
  simp only [sum_const,card_univ,smul_eq_mul,mul_one,hm] at he
  rw [he, ← flagLatticeSpace_finrank_sub, flagLatticeSpace_finrank]
  have hw := weakUpperPair_sum (fun i j => m i * m j)
  rw [← sum_subtype (p := fun p : Fin r × Fin r => p.1 ≤ p.2)
    (univ.filter (fun p => p.1 ≤ p.2)) (by simp) (fun p => m p.1 * m p.2),
    sum_filter,Fintype.sum_prod_type] at hw
  simpa only [sum_filter,sq] using hw

theorem flagEntry_ratio {l : Fin n → Fin (r+1)} {m : Fin (r+1) → ℕ}
    (hm : ∀ i, (univ.filter (fun u => l u = i)).card = m i)
    (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) (hd₁ : ∏ i, d i = 1) :
    (∏ a : FlagEntry l, d a.val.1 / d a.val.2) =
      ∏ i : Fin r, (∏ j with l j < i.succ, d j) ^ (m i.castSucc + m i.succ) := by
  let D (i : Fin (r+1)) := ∏ u with l u = i, d u
  have hD (i) : D i ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hd j
  have hD₁ : ∏ i, D i = 1 := (prod_fiberwise univ l d).trans hd₁
  rw [flagEntry_product l (fun i j => d i / d j)]
  calc
    _ = ∏ i, ∏ j with i < j, D i ^ m j / D j ^ m i := by
      apply prod_congr rfl
      intro i _
      rw [prod_filter, prod_filter]
      apply prod_congr rfl
      intro j _
      simp only [prod_div_distrib,prod_const,prod_pow,hm]
      rcases lt_trichotomy i j with h|h|h
      · rw [ite_eq_left h.le, ite_eq_left h]
      · subst j
        rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]
        exact div_self (pow_ne_zero _ (hD i))
      · rw [ite_eq_right h.not_ge, ite_eq_right h.not_gt]
    _ = _ := by
      rw [flag_jacobian_general D m hD, hD₁, one_pow, div_one]
      apply prod_congr rfl
      intro i _
      have h := prod_fiberwise_eq_prod_filter univ (univ.filter (fun j => j ≤ i.castSucc)) l d
      simp only [mem_filter, mem_univ, true_and] at h
      rw [show (∏ j with j ≤ i.castSucc, D j) = _ from h]
      congr 2


theorem flagEntryTransport_abs_det {l : Fin n → Fin (r+1)} {m : Fin (r+1) → ℕ}
    (hm : ∀ i, (univ.filter (fun u => l u = i)).card = m i)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular) (hu : |R.det| = 1) :
    |(flagEntryTransport l R R⁻¹).det| =
      ∏ i : Fin r, (∏ j with l j < i.succ, |R j j|) ^ (m i.castSucc + m i.succ) := by
  have hd : IsUnit R.det := isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (hu ▸ one_ne_zero))
  let : Invertible R := (R.isUnit_iff_isUnit_det.mpr hd).invertible
  have hs : R⁻¹.IsUpperTriangular := Matrix.blockTriangular_inv_of_blockTriangular hR
  rw [det_of_isUpperTriangular hR, Finset.abs_prod] at hu
  have hn : ∀ i, |R i i| ≠ 0 :=
    fun i => prod_ne_zero_iff.mp (hu ▸ one_ne_zero) i (mem_univ _)
  rw [flagEntryTransport_det l hR hs, abs_prod, ← flagEntry_ratio hm _ hn hu]
  apply prod_congr rfl
  intro a _
  have ht (i : Fin n) : R⁻¹ i i = (R i i)⁻¹ := by
    have hh := congrArg (fun M => M i i) (R.mul_nonsing_inv hd)
    simp only [Matrix.mul_apply, one_apply_eq] at hh
    rw [sum_eq_single i] at hh
    · exact eq_inv_of_mul_eq_one_right hh
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h|h
      · rw [hR h, zero_mul]
      · rw [hs h, mul_zero]
    · simp
  rw [ht,abs_mul,abs_inv,div_eq_mul_inv]

end
end Matrices
