module

public import AiMath.LittlewoodOrderedCompanion
public import AiMath.LittlewoodBinaryFactorizations
public import AiMath.LittlewoodSparseEvent
public import OdlyzkoPoonen.Probability.FiniteBounds
public import OdlyzkoPoonen.Probability.FiniteEvents

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- The actual ordered integral companion event for one fixed binary factor
pair. All integer coefficients of the factors remain unrestricted. -/
def HasFixedBinaryCompanion {N : ℕ} (F : BinaryFactorization (allOnes N))
    (v : Fin N → Bool) : Prop :=
  ∃ A B : ℤ[X], A.Monic ∧ B.Monic ∧
    A.map (Int.castRingHom (ZMod 2))=F.val.1 ∧
    B.map (Int.castRingHom (ZMod 2))=F.val.2 ∧
    signPolynomial v=A*B ∧ 0<A.natDegree ∧ 0<B.natDegree ∧
    A.natDegree≤B.natDegree ∧
    A*normalizedReciprocal B≠normalizedReciprocal (signPolynomial v)

theorem integral_competitor_binary_cover {N : ℕ} (v : Fin N → Bool)
    (hv : HasIntegralCompetitor N (signPolynomial v)) :
    ∃ F : BinaryFactorization (allOnes N), HasFixedBinaryCompanion F v := by
  obtain ⟨A,B,hA,hB,hAB,hd,he,horder,_hne,hrev⟩ := hasIntegralCompetitor_ordered v hv
  let F := actualBinaryFactorization A B hA hB v hAB.symm
  exact ⟨F,A,B,hA,hB,rfl,rfl,hAB,hd,he,horder,hrev⟩

noncomputable local instance binaryFamilyFintype (N : ℕ) :
    Fintype (BinaryFactorization (allOnes N)) :=
  binaryFactorizationFintype (allOnes N) (allOnes_monic N).ne_zero

/-- Keep the sparse event outside the factor-family union. This prevents a
spurious subexponential multiplicity from being applied to Lemma 2.1. -/
theorem integral_competitor_probability_le_binary_sum (N ℓ : ℕ) :
    uniformProbability (fun v : Fin N → Bool => HasIntegralCompetitor N (signPolynomial v)) ≤
      uniformProbability (fun v : Fin N → Bool => HasSparseLargeDivisor N ℓ (signPolynomial v))+
        ∑ F : BinaryFactorization (allOnes N), uniformProbability (fun v : Fin N → Bool =>
          HasFixedBinaryCompanion F v ∧ ¬HasSparseLargeDivisor N ℓ (signPolynomial v)) := by
  let S := fun v : Fin N → Bool => HasSparseLargeDivisor N ℓ (signPolynomial v)
  let E := fun (F : BinaryFactorization (allOnes N)) (v : Fin N → Bool) =>
    HasFixedBinaryCompanion F v ∧ ¬S v
  calc
    _ ≤ uniformProbability (fun v => S v ∨ ∃ F, E F v) := by
      apply uniformProbability_mono
      intro v hv
      by_cases hs : S v
      · exact Or.inl hs
      · obtain ⟨F,hF⟩ := integral_competitor_binary_cover v hv
        exact Or.inr ⟨F,hF,hs⟩
    _ ≤ uniformProbability S+uniformProbability (fun v => ∃ F, E F v) := uniformProbability_or_le_add _ _
    _ ≤ uniformProbability S+∑ F, uniformProbability (E F) :=
      add_le_add (le_refl _) (uniformProbability_exists_le_sum E)

/-- Finite global assembly. The fixed-family probability estimate is an
explicit remaining premise, not asserted here as an already proved result. -/
theorem integral_competitor_probability_le_binary_card (N ℓ : ℕ) (q : ℝ)
    (hlocal : ∀ F : BinaryFactorization (allOnes N),
      uniformProbability (fun v : Fin N → Bool => HasFixedBinaryCompanion F v ∧
        ¬HasSparseLargeDivisor N ℓ (signPolynomial v))≤q) :
    uniformProbability (fun v : Fin N → Bool => HasIntegralCompetitor N (signPolynomial v)) ≤
      uniformProbability (fun v : Fin N → Bool => HasSparseLargeDivisor N ℓ (signPolynomial v))+
        (Nat.card (BinaryFactorization (allOnes N)):ℝ)*q := by
  apply (integral_competitor_probability_le_binary_sum N ℓ).trans
  have hs : (∑ F : BinaryFactorization (allOnes N), uniformProbability (fun v : Fin N → Bool =>
      HasFixedBinaryCompanion F v ∧ ¬HasSparseLargeDivisor N ℓ (signPolynomial v)))≤
      (Nat.card (BinaryFactorization (allOnes N)):ℝ)*q := by
    calc
      _ ≤ ∑ _F : BinaryFactorization (allOnes N), q := Finset.sum_le_sum (fun F _ => hlocal F)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  exact add_le_add (le_refl _) hs

/-- The already proved binary-factor count absorbs any uniform positive
local exponential rate. The sparse probability is still included just once. -/
theorem eventually_binary_companion_union (c : ℝ) (hc : 0<c) :
    ∃ N₀ : ℕ, ∀ N ℓ : ℕ, N₀≤N →
      (∀ F : BinaryFactorization (allOnes N),
        uniformProbability (fun v : Fin N → Bool => HasFixedBinaryCompanion F v ∧
          ¬HasSparseLargeDivisor N ℓ (signPolynomial v))≤Real.exp (-c*N)) →
      uniformProbability (fun v : Fin N → Bool => HasIntegralCompetitor N (signPolynomial v)) ≤
        uniformProbability (fun v : Fin N → Bool => HasSparseLargeDivisor N ℓ (signPolynomial v))+
          Real.exp (-c*N/2) := by
  obtain ⟨N₀,hcount⟩ := uniform_subexponential_binary_factorization_count (c/2) (by positivity)
  refine ⟨N₀,?_⟩
  intro N ℓ hN hlocal
  apply (integral_competitor_probability_le_binary_card N ℓ (Real.exp (-c*N)) hlocal).trans
  apply add_le_add (le_refl _)
  calc
    _ ≤ Real.exp (c/2*N)*Real.exp (-c*N) :=
      mul_le_mul_of_nonneg_right (hcount N hN) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms integral_competitor_binary_cover
#print axioms eventually_binary_companion_union
end AiMath.Littlewood
