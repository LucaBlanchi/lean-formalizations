module

public import Matrices.FixedBlockEstimate
public import Matrices.GapCoordinates
public import Matrices.UnitTriangular
public import Matrices.FrobEntry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


namespace Matrices
open Matrix Real

/-- §2. Weighting the block count by its internal Jacobian leaves only
the adjacent log gaps. No bound for the inverse is assumed. -/
theorem fixed_block_frob {n : ℕ} (a : Fin (n+1) → ℝ) {M c T : ℝ}
    (ha : ∀ i, 0 < a i) (hM : 1 ≤ M) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hu : U.IsUpperTriangular) (hd : ∀ i, U i i = 1) (hb : ∀ i j, |U i j| ≤ 1)
    (hUV : U * V = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (p : Polynomial ℚ)
    (hchar : ∀ B ∈ s, (B.map (Int.castRingHom ℚ)).charpoly = p)
    (hs : ∀ B ∈ s, frob ((diagonal a * U) * B.map (Int.cast : ℤ → ℝ) *
      (V * diagonal (fun k => (a k)⁻¹))) ≤ c*T) :
    (∏ i, ∏ j with i < j, a i / a j) * (s.card : ℝ) ≤
      fixedBlockConstant (n+1) M c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (exp (-((gapCoordinates n (fun j => log (a j))).2 i))) := by
  obtain ⟨W,hw,huw,hwu⟩ := unit_triangular_inverse hd (fun _ _ h => hu h)
  have he : V = W := by
    calc
      V = W * U * V := by rw [hwu, one_mul]
      _ = W := by rw [Matrix.mul_assoc, hUV, mul_one]
  subst V
  have hg (i : Fin n) : exp (-((gapCoordinates n (fun j => log (a j))).2 i)) =
      a i.castSucc / a i.succ := by
    rw [gapCoordinates_gap, neg_sub, exp_sub, exp_log (ha _), exp_log (ha _)]
  simp only [hg]
  apply fixed_block_estimate a ha hM hc hT hgap hu (U := U) (V := W)
    (fun {_ _} h => hw _ _ h) hd hb huw hwu s p hchar
  intro B hB i j
  have H := (frob_entry _ i j).trans (hs B hB)
  simpa only [Matrix.mul_assoc] using H

end Matrices
