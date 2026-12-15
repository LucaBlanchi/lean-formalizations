module

public import Matrices.TwoBlockCountLower

@[expose] public section


namespace Matrices
open Matrix
open scoped ENNReal

theorem twoBlockCount_card_le {ι κ I : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype I] (h : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (M : I → Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L)
    (hz : ∀ i, (M i).toBlocks₂₁ = 0)
    (hc : ∀ i, IsCoprime ((M i).toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly
      ((M i).toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly) :
    (Fintype.card I : ℝ≥0∞) ≤ twoBlockCount L h := by
  classical
  let encode := fun i => ((M i).toBlocks₁₁,(M i).toBlocks₂₂,(M i).toBlocks₁₂)
  have he : Function.Injective encode := by
    intro i j hij
    simp only [encode, Prod.mk.injEq] at hij
    exact hi (Matrix.ext_iff_blocks.mpr ⟨hij.1, hij.2.2, (hz i).trans (hz j).symm, hij.2.1⟩)
  let weight := fun p : Matrix ι ι ℤ × Matrix κ κ ℤ × Matrix ι κ ℤ =>
    if IsCoprime (p.1.map (Int.castRingHom ℚ)).charpoly (p.2.1.map (Int.castRingHom ℚ)).charpoly
    then {X : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ | frob X ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
      (h * fromBlocks (p.1.map Int.cast) (p.2.2.map Int.cast) 0 (p.2.1.map Int.cast) * h⁻¹)
    else 0
  have hw (i : I) : 1 ≤ weight (encode i) := by
    have hm := congrArg (fun N => Matrix.map N (Int.cast : ℤ → ℝ)) (fromBlocks_toBlocks (M i))
    simp only [hz i, Matrix.fromBlocks_map, Matrix.map_zero _ (Int.cast_zero (R := ℝ))] at hm
    simp only [weight, encode, ite_eq_left (hc i), hm]
    rw [Set.indicator_of_mem (show h * (M i).map Int.cast * h⁻¹ ∈ {X | frob X ≤ L} from hf i)]
  calc
    _ = ∑' _i : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' i, weight (encode i) := ENNReal.tsum_le_tsum hw
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective he weight
    _ = twoBlockCount L h := by
      rw [ENNReal.tsum_prod', twoBlockCount]
      apply tsum_congr
      intro B
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro C
      by_cases hp : IsCoprime (B.map (Int.castRingHom ℚ)).charpoly (C.map (Int.castRingHom ℚ)).charpoly
      · simp only [weight, twoBlockTerm, hp, ite_true, conjugateCount]
      · simp only [weight, twoBlockTerm, hp, ite_false, tsum_zero]

theorem twoBlockCountFin_card_le {k l : ℕ} {I : Type*} [Fintype I]
    (h : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (M : I → Matrix (Fin (k+l)) (Fin (k+l)) ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L) :
    let N := fun i => (M i).submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    (∀ i, (N i).toBlocks₂₁ = 0) →
    (∀ i, IsCoprime ((N i).toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly
      ((N i).toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly) →
    (Fintype.card I : ℝ≥0∞) ≤ twoBlockCountFin k l L h := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  intro N hz hc
  refine twoBlockCount_card_le (h.submatrix e e) N ?_ ?_ hz hc
  · intro i j hij
    apply hi
    ext a b
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact Matrix.ext_iff.mpr hij a b
  · intro i
    change frob (h.submatrix e e * ((M i).map Int.cast).submatrix e e * (h.submatrix e e)⁻¹) ≤ L
    rw [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv, frob_submatrix_equiv]
    exact hf i

end Matrices
