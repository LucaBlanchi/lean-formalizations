module

public import AiMath.QuantumHammingMatchingRecurrence

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators

 theorem sign_sum_finset {n : ℕ} (x : Fin n→Bool) (s : Finset (Fin n)) :
    (∑i∈s,sign x i)=((s.filter (fun i=>x i=false)).card:ℝ)-
      ((s.filter (fun i=>x i=true)).card:ℝ) := by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,ih]
    cases hx : x i <;> simp [hi,sign,hx,Finset.filter_insert] <;> ring

 theorem colorful_card_le_color {n : ℕ} (x : Fin n→Bool) (M : Matching n) (b : Bool)
    (hc : Colorful x M) : M.val.card≤(colorSet x b).card := by
  rw [←support_color_card x M b hc]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

/-- The signed residual bias is unchanged on every nonzero-weight matching.
The zero-weight cases are retained, rather than assuming all matchings are
bichromatic. -/
theorem weighted_residual_bias {n : ℕ} (x : Fin n→Bool) (M : Matching n) :
    hWeight x M*(∑i∈residual M,sign x i)=
      (((colorSet x false).card:ℝ)-((colorSet x true).card:ℝ))*hWeight x M := by
  by_cases hc : Colorful x M
  · rw [sign_sum_finset,residual_color_card x M false hc,residual_color_card x M true hc,
      Nat.cast_sub (colorful_card_le_color x M false hc),
      Nat.cast_sub (colorful_card_le_color x M true hc)]
    ring
  · rw [hWeight_zero_of_not_colorful x M hc]
    ring

#print axioms weighted_residual_bias
end AiMath.Quantum.Hamming
