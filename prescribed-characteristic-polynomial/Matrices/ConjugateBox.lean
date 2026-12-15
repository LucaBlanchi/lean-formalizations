module

public import Matrices.Rescale
public import Matrices.UnitInverse
public import Matrices.TriangularEntry
public import Matrices.DiagonalCount

@[expose] public section


namespace Matrices
open Matrix
noncomputable def entryFactor (n : ℕ) (M c : ℝ) :=
  max 1 ((n : ℝ)^2 * ((n+1 : ℝ)^n)^2 * c * M^2)

theorem conjugate_box {n : ℕ} (a : Fin n → ℝ) {M c T : ℝ}
    (ha : ∀ i, 0 < a i) (hM : 0 ≤ M) (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U V B : Matrix (Fin n) (Fin n) ℝ}
    (hu : U.IsUpperTriangular) (hv : V.IsUpperTriangular)
    (hd : ∀ i, U i i = 1) (hb : ∀ i j, |U i j| ≤ 1)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (hs : ∀ i j, |(diagonal a * (U * B * V) * diagonal (fun k => (a k)⁻¹)) i j| ≤ c*T)
    (i j : Fin n) : |B i j| ≤ entryFactor n M c * T * (a j / a i) := by
  have hD : 1 ≤ (n + 1 : ℝ)^n := one_le_pow₀ (by simp)
  have he := triangular_entry a ha (zero_le_one.trans hD) (mul_nonneg hc hT) hM
    hgap hv hu (unit_inverse_bound hd (fun _ _ h => hu h) hb hUV)
    (fun p q => (hb p q).trans hD) (undo_scale a ha _ hs) i j
  have hid : V * (U * B * V) * U = B := by
    rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hVU, one_mul, Matrix.mul_assoc, hVU, mul_one]
  rw [hid] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (div_pos (ha j) (ha i)).le)
  rw [← mul_assoc, mul_right_comm _ T]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT

end Matrices
