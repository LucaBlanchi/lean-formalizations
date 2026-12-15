module

public import Matrices.FlagLatticeMap
public import Matrices.FlagJacobian

@[expose] public section


namespace Matrices

theorem upperPair_product {r : ℕ} {M : Type*} [CommMonoid M] (f : Fin r → Fin r → M) :
    (∏ a : UpperPair r, f a.val.1 a.val.2) = ∏ i, ∏ j with i < j, f i j := by
  rw [← Finset.prod_subtype (p := fun a : Fin r × Fin r => a.1 < a.2)
    (Finset.univ.filter (fun a => a.1 < a.2)) (by simp) (fun a => f a.1 a.2),
    Finset.prod_filter, Fintype.prod_prod_type]
  simp only [Finset.prod_filter]

variable {n : ℕ} {m : Fin (n+1) → ℕ} (R : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ)

/-- The Jacobian in terms of prefix heights, without normalizing the total determinant. -/
theorem flagLatticeMap_abs_det_height (h : ∀ i, (R i).det ≠ 0) :
    |LinearMap.det (flagLatticeMap R)| =
      (∏ i : Fin n, (∏ j with j ≤ i.castSucc, |(R j).det|) ^ (m i.castSucc + m i.succ)) /
        (∏ i, |(R i).det|) ^ (∑ i : Fin n, m i.castSucc) := by
  rw [flagLatticeMap_abs_det R h, upperPair_product
    (fun i j => |(R i).det| ^ m j / |(R j).det| ^ m i)]
  exact flag_jacobian_general (fun i => |(R i).det|) m (fun i => abs_ne_zero.mpr (h i))

end Matrices
