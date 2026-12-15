module

public import Matrices.ExceptionalTame
public import Mathlib.FieldTheory.PolynomialGaloisGroup

@[expose] public section

namespace Matrices

open NumberField Module Polynomial MulAction

variable (f : ℚ[X]) [h : Fact (Irreducible f)]

theorem exceptionalRootNumberField : NumberField (AdjoinRoot f) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot f)).injective
  to_finiteDimensional := Module.Finite.of_basis (AdjoinRoot.powerBasis h.out.ne_zero).basis

omit h in
theorem exceptionalSplitNumberField : NumberField f.SplittingField where

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

theorem exceptional_root_degree : finrank ℚ (AdjoinRoot f) = f.natDegree :=
  (AdjoinRoot.powerBasis h.out.ne_zero).finrank

theorem exceptional_embedding_card :
    Fintype.card (AdjoinRoot f →ₐ[ℚ] f.SplittingField) = finrank ℚ (AdjoinRoot f) := by
  rw [exceptional_root_degree f, ← Polynomial.card_rootSet_eq_natDegree h.out.separable
    (SplittingField.splits f)]
  refine Fintype.card_congr ((AdjoinRoot.equiv f.SplittingField ℚ f h.out.ne_zero).trans ?_)
  exact (Equiv.refl _).subtypeEquiv (fun _ => by simp [mem_rootSet])

theorem exceptional_root_action_injective :
    Function.Injective (exceptionalAction (AdjoinRoot f) f.SplittingField) := by
  intro g h' hg
  apply Polynomial.Gal.ext (p := f)
  intro x hx
  let e := AdjoinRoot.equiv f.SplittingField ℚ f h.out.ne_zero
  obtain ⟨σ,he⟩ := e.surjective ⟨x,by simpa only [mem_aroots, mem_rootSet] using hx⟩
  have hx' : σ (AdjoinRoot.root f) = x := congrArg Subtype.val he
  rw [← hx']
  exact DFunLike.congr_fun (Equiv.ext_iff.mp hg σ) (AdjoinRoot.root f)

theorem exceptional_root_tame
    (hprim : IsPreprimitive (exceptionalAction (AdjoinRoot f) f.SplittingField).range
      (AdjoinRoot f →ₐ[ℚ] f.SplittingField))
    (hproper : (exceptionalAction (AdjoinRoot f) f.SplittingField).range ≠ ⊤)
    {p : ℕ} (hp : p.Prime) (hl : f.natDegree < p) (hd : p ∣ (discr (AdjoinRoot f)).natAbs) :
    2 ≤ (discr (AdjoinRoot f)).natAbs.factorization p ∧
      (discr (AdjoinRoot f)).natAbs.factorization p < f.natDegree := by
  let e := exceptional_embedding_card f
  have hn : Nonempty (AdjoinRoot f →ₐ[ℚ] f.SplittingField) :=
    Fintype.card_pos_iff.mp (by rw [e]; exact finrank_pos)
  let σ := Classical.choice hn
  let : Algebra (AdjoinRoot f) f.SplittingField := σ.toRingHom.toAlgebra
  have : IsGalois ℚ f.SplittingField := {}
  rw [← exceptional_root_degree f] at hl ⊢
  exact exceptional_tame_bounds e (exceptional_root_action_injective f) hprim hproper hp hl hd

end Matrices
