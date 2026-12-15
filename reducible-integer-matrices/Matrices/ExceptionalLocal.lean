module

public import Matrices.ExceptionalModular
public import Matrices.ExceptionalCompletion

@[expose] public section

namespace Matrices

open NumberField Polynomial Finset

attribute [local instance] exceptionalRootNumberField exceptionalSplitNumberField

/-- Local completion at a tame prime, uniformly over polynomials in the
chosen prefix fibre. The output bounds any one later residue. -/
theorem exceptional_local {n p k : ℕ} [Fact p.Prime] (hl : n < p) (S : Finset ℤ[X])
    (hS : ∀ P ∈ S, P.Monic ∧ P.natDegree = n ∧
      ∃ f : ℚ[X], ∃ _h : Fact (Irreducible f), P.map (algebraMap ℤ ℚ) = f ∧
        k ≤ (discr (AdjoinRoot f)).natAbs.factorization p)
    (hc : ∀ P ∈ S, ∀ Q ∈ S, ∀ j ≤ n-k, P.coeff (n-j) = Q.coeff (n-j))
    (i : ℕ) :
    (S.image fun P => (P.coeff i : ZMod p)).card ≤ exceptionalCompletionBound n := by
  classical
  let F := AlgebraicClosure (ZMod p)
  have hh (P : ↥S) : ∃ x : Fin n → F, P.val.map (Int.castRingHom F) = exceptionalRootProduct x ∧
      Nat.card (Set.range x) ≤ n-k := by
    obtain ⟨hm,hd,f,h,he,hk⟩ := hS P P.property
    obtain ⟨x,hx,hb⟩ := exceptional_modular hl _ hm hd f he
    exact ⟨x,hx,hb.trans (Nat.sub_le_sub_left hk n)⟩
  choose v hv hb using hh
  let R := univ.image v
  have hr : R.card ≤ exceptionalCompletionBound n := by
    have hu : Fintype.card (Fin n) < p := by simpa
    conv_rhs => rw [← Fintype.card_fin n]
    apply exceptional_completions (l := n-k) hu R
    · intro x hx
      obtain ⟨P,_,rfl⟩ := mem_image.mp hx
      exact hb P
    · intro x hx y hy j hj
      obtain ⟨P,_,rfl⟩ := mem_image.mp hx
      obtain ⟨Q,_,rfl⟩ := mem_image.mp hy
      rw [← hv, ← hv, coeff_map, coeff_map, Fintype.card_fin, hc P P.property Q Q.property j hj]
  rw [← card_image_of_injective _ (algebraMap (ZMod p) F).injective]
  refine (card_le_card (t := R.image fun x => (exceptionalRootProduct x).coeff i) ?_).trans
    (card_image_le.trans hr)
  intro x hx
  obtain ⟨_,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨v ⟨P,hP⟩,mem_image_of_mem _ (mem_univ _),?_⟩
  rw [← hv, coeff_map, map_intCast]
  rfl

end Matrices
