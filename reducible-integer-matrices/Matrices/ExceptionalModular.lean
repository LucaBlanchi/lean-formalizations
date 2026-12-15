module

public import Matrices.ExceptionalRootAction
public import Matrices.ExceptionalRootReduction
public import Matrices.IntegralFrobenius

@[expose] public section

namespace Matrices

open NumberField Module Polynomial

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

/-- Distinct geometric roots modulo a tame prime, without assuming that
the chosen integral generator gives a maximal order. -/
theorem exceptional_modular {n p : ℕ} [hp : Fact p.Prime] (hl : n < p)
    (P : ℤ[X]) (hm : P.Monic) (hd : P.natDegree = n)
    (f : ℚ[X]) [h : Fact (Irreducible f)] (he : P.map (algebraMap ℤ ℚ) = f) :
    ∃ x : Fin n → AlgebraicClosure (ZMod p),
      P.map (Int.castRingHom _) = exceptionalRootProduct x ∧
      Nat.card (Set.range x) ≤ n - (discr (AdjoinRoot f)).natAbs.factorization p := by
  classical
  have hc : finrank ℚ (AdjoinRoot f) = n := by
    rw [exceptional_root_degree, ← he, hm.natDegree_map, hd]
  have hi : aeval (AdjoinRoot.root f) P = 0 := by
    rw [AdjoinRoot.aeval_eq_of_algebra, he, AdjoinRoot.mk_self]
  let a : 𝓞 (AdjoinRoot f) := ⟨_,⟨P,hm,hi⟩⟩
  have ha : aeval a P = 0 := by
    apply Subtype.ext
    change (IsScalarTower.toAlgHom ℤ (𝓞 (AdjoinRoot f)) (AdjoinRoot f)) (aeval a P) = 0
    rw [← aeval_algHom_apply]
    exact hi
  let e : Fin n ≃ (AdjoinRoot f →ₐ[ℚ] f.SplittingField) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, exceptional_embedding_card, hc])
  have hs : Function.Injective (fun j => e j (a:AdjoinRoot f)) :=
    fun _ _ heq => e.injective (AdjoinRoot.algHom_ext heq)
  let : IsGalois ℚ f.SplittingField := {}
  obtain ⟨r,_,_⟩ := exists_integral_frobenius f.SplittingField p
  simpa only [hd] using exceptional_root_reduction e e.injective
    ((Fintype.card_fin _).trans hc.symm) r hp.out (hc.trans_lt hl)
    P hm (hd.trans hc.symm) a ha hs

end Matrices
