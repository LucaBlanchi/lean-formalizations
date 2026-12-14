module

public import AiMath.LittlewoodColoredBinomialEntropy
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical BigOperators

/-- A single-array prescription: the number of exceptions, their actual
positions, and one residue/color at each chosen position. The cardinality
index is determined by the chosen set, so adds no extra choices. -/
abbrev SinglePrescription (N s B : ℕ) :=
  Σ k : Fin (s+1), Σ T : {T : Finset (Fin N) // T.card=k.val}, T.val → Fin B

theorem singlePrescription_card (N s B : ℕ) :
    Fintype.card (SinglePrescription N s B)=
      ∑ k : Fin (s+1),N.choose k.val*B^k.val := by
  simp only [SinglePrescription,Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  apply Finset.sum_congr rfl
  intro k _
  have he (T : {T : Finset (Fin N) // T.card=k.val}) : B^T.val.card=B^k.val := by rw [T.property]
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_finset_len,Fintype.card_fin]

theorem singlePrescription_count (N s B : ℕ) :
    (Nat.card (SinglePrescription N s B):ℝ)=coloredBinomialPartialSum N s B := by
  rw [Nat.card_eq_fintype_card,singlePrescription_card]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => (N.choose k : ℝ)*(B:ℝ)^k) (s+1)

/-- The precise entropy bound counts actual exceptional sets and residue
assignments, not just a formal binomial expression. -/
theorem singlePrescription_entropy_count {η : ℝ} (hη : 0<η) (hhalf : η<1/2) (n : ℕ) :
    (Nat.card (SinglePrescription (n+1) (Nat.floor (η*(n:ℝ))) 8):ℝ)≤
      (1/(1-η))*Real.exp ((n:ℝ)*(Real.binEntropy η+η*Real.log 8)) := by
  rw [singlePrescription_count]
  exact single_prescription_entropy_bound hη hhalf n

#print axioms singlePrescription_entropy_count
end AiMath.Littlewood
