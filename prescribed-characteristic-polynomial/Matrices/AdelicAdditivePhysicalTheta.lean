module

public import Matrices.AdelicAdditiveJacSplit
public import Matrices.AdelicAdditiveDistinct

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {r : ℕ} {m : Fin (r+1) → ℕ}
local notation "φ" => algebraMap ℚ RatA

theorem physical_theta_majorize_succ {I : Type*} [Countable I] {β : Fin r → Type*} [∀ i, Countable (β i)]
    (M : I → BlockFamily m ℚ) (hM : Function.Injective M)
    (hu : ∀ x i j, j < i → M x i j = 0)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ) (hd : ∀ x i, M x i i = B i)
    (Z : ∀ i : Fin r, β i → Matrix (Fin (m i.castSucc)) (Fin (m i.succ)) ℚ)
    (p : I → ∀ i, β i)
    (hz : ∀ x (i : Fin r), M x i.castSucc i.succ - Z i (p x i) ∈
      LinearMap.range (sylvester (B i.castSucc) (B i.succ)))
    (hs : ∀ i j : Fin r, i < j → ∀ y z,
      OffsetStep (B i.castSucc) (B i.succ) (B j.castSucc) (B j.succ) (Z i y) (Z j z))
    (g : Layers m) (T : ℝ) (b : Fin r → ℝ≥0∞)
    (hc : ∀ i : Fin r, physicalJac (g i.castSucc) (g i.succ) *
      (∑' y : β i, adjacentMean (B i.castSucc) (B i.succ) (Z i y)
        (physicalBlock (g i.castSucc) (g i.succ) T)) ≤
      ENNReal.ofReal (2*T)^(m i.castSucc*m i.succ) * b i) :
    adelicJac m g *
      (∫⁻ u in adelicUnipotentCell ℚ m, ∑' x : I, ∏ ij : UpperPair (r+1),
        physicalBlock (g ij.val.1) (g ij.val.2) T
          (upperConj (mapBlocks φ (M x)) u ij.val.1 ij.val.2)
          ∂adelicUnipotentHaar ℚ m) ≤
      ENNReal.ofReal (2*T)^(∑ p : UpperPair (r+1), m p.val.1 * m p.val.2) * ∏ i, b i := by
  apply le_trans _ (physical_split_le g T _ b hc)
  exact mul_le_mul_right (theta_majorize M hM hu B hd Z p hz hs
    (fun i j => physicalBlock (g i) (g j) T) (fun _ _ => physicalBlock_measurable _ _ _)) _

theorem physical_distinct_edge {ι : Type*} [Unique ι] {n a : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ) (C : Matrix (Fin a) (Fin a) ℚ)
    (hs : Function.Surjective (sylvester B C)) (Z : ι → Matrix (Fin n) (Fin a) ℚ)
    (g : LayerGroup n) (h : LayerGroup a) (T : ℝ) :
    physicalJac g h * (∑' i : ι, adjacentMean B C (Z i) (physicalBlock g h T)) =
      ENNReal.ofReal (2*T)^(n*a) * 1 := by
  rw [tsum_eq_single (default : ι) (fun _ hi => (hi (Subsingleton.elim _ _)).elim),adjacentMean_distinct B C hs _ _ (physicalBlock_measurable g h T),
    physicalJac_integral,mul_one]


def adjacentProduct : {k : ℕ} → (Fin k → Fin k → ℝ≥0∞) → ℝ≥0∞
  | 0, _ => 1
  | k+1, b => ∏ i : Fin k, b i.castSucc i.succ

theorem physical_theta_majorize {k : ℕ} {m : Fin k → ℕ} (hk : 0 < k)
    {I : Type*} [Countable I] {β : Fin k → Fin k → Type*} [∀ i j, Countable (β i j)]
    (M : I → BlockFamily m ℚ) (hM : Function.Injective M)
    (hu : ∀ x i j, j < i → M x i j = 0)
    (B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ) (hd : ∀ x i, M x i i = B i)
    (Z : ∀ i j, β i j → Matrix (Fin (m i)) (Fin (m j)) ℚ)
    (hx : ∀ i j : Fin k, j.val = i.val+1 → ∀ x, ∃ z, M x i j - Z i j z ∈
      LinearMap.range (sylvester (B i) (B j)))
    (hs : ∀ i j s l : Fin k, i < s → s < l → ∀ y z,
      OffsetStep (B i) (B j) (B s) (B l) (Z i j y) (Z s l z))
    (g : Layers m) (T : ℝ) (b : Fin k → Fin k → ℝ≥0∞)
    (hc : ∀ i j : Fin k, j.val = i.val+1 → physicalJac (g i) (g j) *
      (∑' y : β i j, adjacentMean (B i) (B j) (Z i j y)
        (physicalBlock (g i) (g j) T)) ≤
      ENNReal.ofReal (2*T)^(m i*m j) * b i j) :
    adelicJac m g *
      (∫⁻ u in adelicUnipotentCell ℚ m, ∑' x : I, ∏ ij : UpperPair k,
        physicalBlock (g ij.val.1) (g ij.val.2) T
          (upperConj (mapBlocks φ (M x)) u ij.val.1 ij.val.2)
          ∂adelicUnipotentHaar ℚ m) ≤
      ENNReal.ofReal (2*T)^(∑ p : UpperPair k, m p.val.1 * m p.val.2) * adjacentProduct b := by
  cases k with
  | zero => omega
  | succ k =>
    exact physical_theta_majorize_succ (β := fun i => β i.castSucc i.succ)
      M hM hu B hd (fun i => Z i.castSucc i.succ)
      (fun x i => (hx _ _ (show i.succ.val = i.castSucc.val + 1 from rfl) x).choose)
      (fun x i => (hx i.castSucc i.succ rfl x).choose_spec)
      (fun i j h => hs _ _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr h) Fin.castSucc_lt_succ)
      g T (fun i => b i.castSucc i.succ) (fun i => hc i.castSucc i.succ rfl)

end
end Matrices.Prescribed
