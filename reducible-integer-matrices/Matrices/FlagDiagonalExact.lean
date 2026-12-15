module

public import Matrices.FlagEntryPattern
public import Matrices.FlagDiagonalCoprime
public import Matrices.JointGalois

@[expose] public section


namespace Matrices
open Matrix Polynomial
noncomputable section
variable {r : ℕ}

theorem conjugate_flag_charpoly (m : Fin r → ℕ) (hm : ∀ i, 0 < m i)
    (A : OrderedSquare m ℤ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (hv : validFlagData m ((γ⁻¹).val * A * γ.val)) :
    A.charpoly = ∏ i, ((flagBlockData m ((γ⁻¹).val * A * γ.val)).1 i).charpoly := by
  let M := (γ⁻¹).val * A * γ.val
  have ht : M.BlockTriangular (flagLevel m) := by
    intro x y h
    obtain ⟨⟨i,a⟩,rfl⟩ := (orderedBlockIndex m).surjective x
    obtain ⟨⟨j,b⟩,rfl⟩ := (orderedBlockIndex m).surjective y
    have hij : j < i := by simpa [flagLevel] using h
    exact Matrix.ext_iff.mpr (hv.1 i j hij) a b
  have hs : Finset.univ.image (flagLevel m) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (flagLevelEquiv m i ⟨0,hm i⟩).property⟩
  have he : M.charpoly = A.charpoly := by
    unfold M
    rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
  rw [← he,ht.charpoly,hs]
  apply Finset.prod_congr rfl
  intro i _
  exact (Matrix.charpoly_reindex (flagLevelEquiv m i).symm (M.toSquareBlock (flagLevel m) i)).symm

theorem flag_diagonal_exact (m : Fin r → ℕ) (hm : ∀ i, 0 < m i)
    (A : OrderedSquare m ℤ) (γ : GL (Fin (∑ i, m i)) ℤ) (f : Fin r → ℚ[X])
    (hf : ∀ i, (f i).Monic ∧ (f i).natDegree = m i)
    (hc : Pairwise fun i j => IsCoprime (f i) (f j))
    (he : (A.map (Int.castRingHom ℚ)).charpoly = ∏ i, f i)
    (hs : HasFlagColumns m γ (flagKernel (A.map (Int.castRingHom ℚ)).toLin' f)) (i : Fin r) :
    (((flagBlockData m ((γ⁻¹).val * A * γ.val)).1 i).charpoly.map (Int.castRingHom ℚ)) = f i := by
  let M := (γ⁻¹).val * A * γ.val
  let B := (flagBlockData m M).1
  let b j := (B j).charpoly.map (Int.castRingHom ℚ)
  have he' : (∏ j, b j) = ∏ j, f j := by
    rw [← he,Matrix.charpoly_map,conjugate_flag_charpoly m hm A γ
      (flag_coprime_conjugate m A γ f hs hc), Polynomial.map_prod]
  have hdiv : b i ∣ f i ^ m i := by
    unfold b
    rw [← Matrix.charpoly_map]
    exact flag_diagonal_dvd m A γ f hs i
  have hc' : IsCoprime (f i) (∏ j ∈ Finset.univ.erase i, f j) :=
    IsCoprime.prod_right fun j hj => hc (Finset.mem_erase.mp hj).1.symm
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le ((B i).charpoly_monic.map _)
    (hf i).1 ((hc'.pow_left.of_isCoprime_of_dvd_left hdiv).dvd_of_dvd_mul_right ?_) ?_
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at he'
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← he']
    exact dvd_mul_right _ _
  · rw [(hf i).2, (B i).charpoly_monic.natDegree_map,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

def RationalFullGalois (m : Fin r → ℕ) (f : Fin r → ℚ[X]) : Prop :=
  ∃ g : Fin r → ℤ[X], (∀ i, (g i).map (Int.castRingHom ℚ) = f i) ∧ FullJointGalois m g

def HasBadPattern (m : Fin r → ℕ) (p : ℚ[X]) : Prop :=
  ∃ f : Fin r → ℚ[X], (∀ i, (f i).Monic ∧ (f i).natDegree = m i) ∧
    Pairwise (fun i j => IsCoprime (f i) (f j)) ∧ p = ∏ i, f i ∧ ¬ RationalFullGalois m f

end
end Matrices

