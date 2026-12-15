module

public import Matrices.IntegerBasisDet
public import Matrices.BlockTriangular
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section


namespace Matrices
open Module Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {r : ℕ} (b : Basis ι R M) (level : ι → Fin r)

abbrev LevelIndex {ι : Type*} {r : ℕ} (level : ι → Fin r) :=
  Σ i, {j : ι // level j = i}

noncomputable def levelBasis : Basis (LevelIndex level) R M :=
  b.reindex (Equiv.sigmaFiberEquiv level).symm

@[simp] theorem levelBasis_apply (a : LevelIndex level) :
    levelBasis b level a = b a.2.val := by
  rw [levelBasis, Basis.reindex_apply]; rfl

theorem levelBasis_image {V : Type*} (f : M → V) (i : Fin (r+1)) :
    (f ∘ levelBasis b level) '' {a | a.1.val < i.val} =
      (f ∘ b) '' {j | (level j).val < i.val} := by
  ext x
  constructor
  · rintro ⟨⟨k,j,hj⟩,hk,rfl⟩
    exact ⟨j, by simpa only [Set.mem_ofPred_eq,hj] using hk, by simp⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨level j,j,rfl⟩,hj,by simp⟩

theorem levelBasis_prefix (i : Fin (r+1)) :
    span R (levelBasis b level '' {a | a.1.val < i.val}) =
      span R (b '' {j | (level j).val < i.val}) :=
  congrArg (span R) (levelBasis_image b level id i)

variable [Fintype ι]

def levelSize (level : ι → Fin r) (i : Fin r) := Fintype.card {j : ι // level j = i}

noncomputable def levelIndexEquiv :
    LevelIndex level ≃ BlockIndex (levelSize level) :=
  Equiv.sigmaCongrRight fun _ => Fintype.equivFin _

noncomputable def blockBasis : Basis (BlockIndex (levelSize level)) R M :=
  (levelBasis b level).reindex (levelIndexEquiv level)

theorem blockBasis_image {V : Type*} (f : M → V) (i : Fin (r+1)) :
    (f ∘ blockBasis b level) '' {a | a.1.val < i.val} =
      (f ∘ b) '' {j | (level j).val < i.val} := by
  rw [← levelBasis_image b level f]
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(levelIndexEquiv level).symm a,ha,by simp [blockBasis]⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨levelIndexEquiv level a,ha,by simp [blockBasis]⟩

theorem blockBasis_prefix (i : Fin (r+1)) :
    span R (blockBasis b level '' {a | a.1.val < i.val}) =
      span R (b '' {j | (level j).val < i.val}) :=
  congrArg (span R) (blockBasis_image b level id i)

variable {n : ℕ} (c : Basis ι ℤ (Fin n → ℤ))

theorem blockBasis_card :
    Fintype.card (BlockIndex (levelSize level)) = Fintype.card ι :=
  Fintype.card_congr ((levelIndexEquiv level).symm.trans (Equiv.sigmaFiberEquiv level))

theorem blockBasis_abs_det (e : BlockIndex (levelSize level) ≃ Fin n) :
    |(Matrix.of fun i j => blockBasis c level (e.symm j) i).det| = 1 :=
  by simpa only [Basis.reindex_apply] using integer_basis_abs_det ((blockBasis c level).reindex e)

theorem blockBasis_abs_det_of_card (h : Fintype.card ι = n) :
    ∃ e : BlockIndex (levelSize level) ≃ Fin n,
      |(Matrix.of fun i j => blockBasis c level (e.symm j) i).det| = 1 :=
  ⟨Fintype.equivFinOfCardEq ((blockBasis_card level).trans h), blockBasis_abs_det level c _⟩

theorem blockBasis_unimodular :
    ∃ e : BlockIndex (levelSize level) ≃ Fin n,
      |(Matrix.of fun i j => blockBasis c level (e.symm j) i).det| = 1 := by
  apply blockBasis_abs_det_of_card level c
  rw [← finrank_eq_card_basis c, finrank_pi, Fintype.card_fin]

end Matrices
