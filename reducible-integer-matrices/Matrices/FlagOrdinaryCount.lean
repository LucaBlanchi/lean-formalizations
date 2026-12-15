module

public import Matrices.FlagCountIntegral
public import Matrices.FlagCube

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal

variable {r : ℕ} {m : Fin r → ℕ}
    (B R S : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℝ) (L : ℝ)

theorem flag_count_integral_volume
    (hb : ∀ i, B i ∈ integralBlock (Fin (m i)) (Fin (m i)))
    (hp : ∀ i j, i < j → IsCoprime (B i).charpoly (B j).charpoly)
    (hR : ∀ i, (R i).det ≠ 0) (hS : ∀ i, (S i).det ≠ 0) (hL : 0 < L) :
    (∫⁻ x in flagCube m, ∑' z : ∀ a, UpperEntries m ℤ a,
      {A : Matrix (BlockIndex m) (BlockIndex m) ℝ | frob A ≤ L}.indicator
        (fun _ => (1 : ℝ≥0∞)) (flattenBlock (flagTransport B R S (fun a => (x a, z a))))
      ) *
      (∏ a : UpperPair r, ENNReal.ofReal (|(R a.val.1).det| ^ m a.val.2 *
        |(S a.val.2).det| ^ m a.val.1)) ≤
    ENNReal.ofReal L ^ (∑ a : UpperPair r, m a.val.1 * m a.val.2) *
      ∏ a : UpperPair r, matrixVolume (Fin (m a.val.1)) (Fin (m a.val.2)) {X | frob X ≤ 1} := by
  rw [← flagCubeMeasure_pi]
  exact flag_count_integral hb hp hR hS hL

end Matrices
