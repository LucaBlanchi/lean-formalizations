module

public import Matrices.PrimaryIntegralUpper
public import Matrices.FrobReindex

@[expose] public section


namespace Matrices
open Matrix

def validPrimaryBlocks {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (m : ℕ) (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : Prop :=
  (Irreducible (M.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly ∧
    (M.toBlocks₂₂.map (Int.castRingHom ℚ)).charpoly =
      (M.toBlocks₁₁.map (Int.castRingHom ℚ)).charpoly ^ (m+1)) ∧
    M.toBlocks₁₂ ∈ primaryUpper m M.toBlocks₁₁ M.toBlocks₂₂

open scoped ENNReal

theorem primaryBlockCount_card_le (m : ℕ) {ι κ I : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Fintype I] (h : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (M : I → Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L)
    (hz : ∀ i, (M i).toBlocks₂₁ = 0)
    (hc : ∀ i, validPrimaryBlocks m (M i)) :
    (Fintype.card I : ℝ≥0∞) ≤ primaryBlockCount m L h := by
  classical
  let encode := fun i => ((M i).toBlocks₁₁,(M i).toBlocks₂₂,(M i).toBlocks₁₂)
  have he : Function.Injective encode := by
    intro i j hij
    simp only [encode, Prod.mk.injEq] at hij
    exact hi (Matrix.ext_iff_blocks.mpr ⟨hij.1, hij.2.2, (hz i).trans (hz j).symm, hij.2.1⟩)
  let weight := fun p : Matrix ι ι ℤ × Matrix κ κ ℤ × Matrix ι κ ℤ =>
    if Irreducible (p.1.map (Int.castRingHom ℚ)).charpoly ∧
      (p.2.1.map (Int.castRingHom ℚ)).charpoly = (p.1.map (Int.castRingHom ℚ)).charpoly ^ (m+1)
    then (primaryUpper m p.1 p.2.1).indicator (fun Z => frobIndicator L
      (h * fromBlocks (p.1.map Int.cast) (Z.map Int.cast) 0 (p.2.1.map Int.cast) * h⁻¹)) p.2.2
    else 0
  have hw (i : I) : 1 ≤ weight (encode i) := by
    have hm := congrArg (fun N => Matrix.map N (Int.cast : ℤ → ℝ)) (fromBlocks_toBlocks (M i))
    simp only [hz i, Matrix.fromBlocks_map, Matrix.map_zero _ (Int.cast_zero (R := ℝ))] at hm
    simp only [weight, encode, ite_eq_left (hc i).1, Set.indicator_of_mem (hc i).2, frobIndicator, hm]
    rw [Set.indicator_of_mem (show h * (M i).map Int.cast * h⁻¹ ∈ {X | frob X ≤ L} from hf i)]
  calc
    _ = ∑' _i : I, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑' i, weight (encode i) := ENNReal.tsum_le_tsum hw
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective he weight
    _ = primaryBlockCount m L h := by
      rw [ENNReal.tsum_prod', primaryBlockCount]
      apply tsum_congr
      intro B
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro C
      by_cases hp : Irreducible (B.map (Int.castRingHom ℚ)).charpoly ∧
          (C.map (Int.castRingHom ℚ)).charpoly = (B.map (Int.castRingHom ℚ)).charpoly ^ (m+1)
      · simp only [weight, primaryBlockTerm, hp, conjugateCount]
        exact (tsum_subtype (primaryUpper m B C) (fun Z => frobIndicator L
          (h * fromBlocks (B.map Int.cast) (Z.map Int.cast) 0 (C.map Int.cast) * h⁻¹))).symm
      · simp only [weight, primaryBlockTerm, hp, ite_false, tsum_zero]

theorem primaryBlockCountFin_card_le (m : ℕ) {k l : ℕ} {I : Type} [Fintype I]
    (h : Matrix (Fin (k+l)) (Fin (k+l)) ℝ)
    (M : I → Matrix (Fin (k+l)) (Fin (k+l)) ℤ) {L : ℝ} (hi : Function.Injective M)
    (hf : ∀ i, frob (h * (M i).map Int.cast * h⁻¹) ≤ L) :
    let N := fun i => (M i).submatrix (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)) finSumFinEquiv
    (∀ i, (N i).toBlocks₂₁ = 0) →
    (∀ i, validPrimaryBlocks m (N i)) →
    (Fintype.card I : ℝ≥0∞) ≤ primaryBlockCountFin m k l L h := by
  let e : Fin k ⊕ Fin l ≃ Fin (k+l) := finSumFinEquiv
  intro N hz hc
  refine primaryBlockCount_card_le m (h.submatrix e e) N ?_ ?_ hz hc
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
