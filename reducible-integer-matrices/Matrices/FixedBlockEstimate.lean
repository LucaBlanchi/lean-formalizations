module

public import Matrices.ConjugateBox
public import Matrices.GapProduct
public import Matrices.FixedCharpolyWeighted

@[expose] public section


namespace Matrices
open Matrix

noncomputable def fixedBlockConstant (k : ℕ) (M c : ℝ) :=
  let D := entryFactor k M c
  (((k^k : ℕ) : ℝ) * ∏ i : Fin k, ∏ _j with i < _j, ((M+2*D)*(1+2*D))) * M^(k^2)

theorem fixed_block_estimate {n : ℕ} (a : Fin (n+1) → ℝ) {M c T : ℝ}
    (ha : ∀ i, 0 < a i) (hM : 1 ≤ M) (hc : 0 ≤ c) (hT : 1 ≤ T)
    (hgap : ∀ i j, i ≤ j → a i / a j ≤ M)
    {U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hu : U.IsUpperTriangular) (hv : V.IsUpperTriangular)
    (hd : ∀ i, U i i = 1) (hb : ∀ i j, |U i j| ≤ 1)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (s : Finset (Matrix (Fin (n+1)) (Fin (n+1)) ℤ))
    (p : Polynomial ℚ)
    (hchar : ∀ B ∈ s, (B.map (Int.castRingHom ℚ)).charpoly = p)
    (hs : ∀ B ∈ s, ∀ i j, |(diagonal a * (U * B.map (Int.cast : ℤ → ℝ) * V) *
      diagonal (fun k => (a k)⁻¹)) i j| ≤ c*T) :
    (∏ i, ∏ j with i < j, a i / a j) * (s.card : ℝ) ≤
      fixedBlockConstant (n+1) M c * T^((n+1)^2-(n+1)) *
      ∏ i : Fin n, max T⁻¹ (a i.castSucc / a i.succ) := by
  have hr (i j) (h : i < j) := hgap i j h.le
  have hD : 1 ≤ entryFactor (n+1) M c := le_max_left _ _
  have hx := fixed_charpoly_weighted_count a ha hr hT hD p s hchar (fun B hB =>
    conjugate_box a ha (zero_le_one.trans hM) hc (zero_le_one.trans hT)
      hgap hu hv hd hb hUV hVU (hs B hB))
  simp only [one_div] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left (gap_product_le_adjacent hT hM ha hr)
    (by positivity)).trans ?_)
  unfold fixedBlockConstant
  exact le_of_eq (by dsimp; ring)
end Matrices
