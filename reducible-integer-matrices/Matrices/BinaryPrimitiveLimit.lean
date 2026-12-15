module

public import Matrices.BinaryScaleLimit

@[expose] public section


namespace Matrices
open Filter Finset Real
open scoped Topology
noncomputable section

theorem realZetaNat_pos {n : ℕ} (hn : 1 < n) : 0 < realZetaNat n := by
  have hs := Real.summable_one_div_nat_pow.mpr hn
  have he := hs.sum_le_tsum ({1} : Finset ℕ) (fun _ _ => by positivity)
  exact lt_of_lt_of_le (by simp) he

variable {n : ℕ} {w : Submodule ℚ (Fin n → ℚ) → ℝ} {L : ℝ}

theorem primitiveWeight_limit (hn : 2 < n) (h : PowerLimit n (latticeWeight w) L) :
    PowerLimit n (primitiveWeight w) (L / (realZetaNat (n-1) * realZetaNat n)) := by
  obtain ⟨_,h₁⟩ := h.inverse (d := 1) (by omega)
  obtain ⟨c,h₂⟩ := h₁.inverse (d := 0) (by omega)
  rw [← primitiveWeight_mobius] at h₂
  have h₃ := (h₂.forward (d := 0) (by omega)).forward (d := 1) (by omega)
  rw [← latticeWeight_scales,Nat.sub_zero] at h₃
  have he := tendsto_nhds_unique h.limit h₃.limit
  rw [← mul_assoc] at he
  rw [he,mul_div_cancel_left₀ _ (mul_pos (realZetaNat_pos (by omega)) (realZetaNat_pos (by omega))).ne']
  exact h₂

theorem latticeWeight_bound [NeZero n] {C : ℝ} (hc : 0 ≤ C) (hw : ∀ W, |w W| ≤ C)
    (X : ℝ) (hx : 0 ≤ X) :
    |latticeWeight w X| ≤ (2 * binaryCost n * C) * X^n := by
  classical
  have hh : ((binaryLattices n X).card : ℝ) ≤ 2 * binaryCost n * X^n :=
    (Nat.cast_le.mpr (Finset.card_image_le (s := binaryPairs n X) (f := binarySpan))).trans
      (binaryPairs_card hx)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := binaryLattices n X) (fun L _ => hw (latticePlane L))).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_right_comm (2 * binaryCost n)]
  exact mul_le_mul_of_nonneg_right hh hc

theorem planes_of_lattice_limit (hn : 2 < n) {C : ℝ} (hc : 0 ≤ C) (hw : ∀ W, |w W| ≤ C)
    (h : Tendsto (normalizedSum n (latticeWeight w)) atTop (𝓝 L)) :
    Tendsto (normalizedSum n (primitiveWeight w)) atTop
      (𝓝 (L / (realZetaNat (n-1) * realZetaNat n))) := by
  have : NeZero n := ⟨by omega⟩
  have hb : ∀ X, X < 1 → latticeWeight w X = 0 := by
    intro X hx
    rw [latticeWeight_scales,scaleSum_vanish _ _ hx]
  have hp := binaryCost_pos n
  apply (primitiveWeight_limit hn (w := w) (L := L) _).limit
  refine ⟨hb,⟨2 * binaryCost n * C,by positivity,?_⟩,h⟩
  intro X
  rcases lt_or_ge X 1 with hx|hx
  · rw [normalizedSum,hb X hx,zero_div,abs_zero]
    positivity
  · have hX := zero_lt_one.trans_le hx
    rw [normalizedSum,abs_div,abs_of_pos (pow_pos hX _),div_le_iff₀ (pow_pos hX _)]
    exact latticeWeight_bound hc hw X hX.le

end
end Matrices
