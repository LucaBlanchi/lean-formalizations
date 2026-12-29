module

public import Proofs.ShiftIntegrals
public import Proofs.ShiftPatterns

@[expose] public section

namespace ZeroSeminorm.Encoding

open Finset MeasureTheory
noncomputable section

variable {D : Data} {μ : Measure (space D)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (advance D 1) μ μ)
    {y : ℕ → ℝ} (hy : ∀ i, ∫ x, column D i x ∂μ = y i)

include hμ hy in
theorem integral_strip (j : ℕ) (n : ℕ) :
    (n:ℝ) * (((D.den j:ℝ)+1) * |eval D.u j y|) ≤
      (n:ℝ) * D.num j + ((D.den j:ℝ)+1) * margin D D.u j := by
  let q := (D.den j:ℝ)+1
  let g (x : space D) : ℤ := ∑ t ∈ Ico (0:ℤ) n, dot D.u j (primary x.val t)
  have hc : Continuous (fun x => q * (g x:ℝ)) :=
    continuous_const.mul (cast_cont (continuous_finsetSum _ (fun t _ =>
      (continuous_dot D.u j t).comp (continuous_subtype_val (p:=fun x => x ∈ space D)))))
  have hb (x : space D) : |q * (g x:ℝ)| ≤ (n:ℝ) * D.num j + q * margin D D.u j := by
    have H := x.property.2 j 0 n (by omega)
    rw [bound,sub_zero,mul_comm (D.num j:ℤ)] at H
    rw [abs_mul,abs_of_nonneg (show 0 ≤ q by unfold q;positivity)]
    unfold q g
    exact_mod_cast H
  have H := integrated_bound (μ:=μ) hc hb
  have he : ∫ x, (g x:ℝ) ∂μ = (n:ℝ)*eval D.u j y := block_integral hμ hy _ _ _
  rw [integral_const_mul,he,abs_mul,abs_of_nonneg (show 0 ≤ q by unfold q;positivity),
    abs_mul,abs_of_nonneg (Nat.cast_nonneg n),mul_left_comm] at H
  exact H

include hμ hy in
theorem strip_limit (j : ℕ) :
    ((D.den j:ℝ)+1) * |eval D.u j y| ≤ D.num j := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt ((((D.den j:ℝ)+1) * margin D D.u j) /
    (((D.den j:ℝ)+1) * |eval D.u j y| - D.num j))
  have := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  linarith [integral_strip hμ hy j n]

theorem within (h : y ∈ encoded D) : y ∈ body D := by
  obtain ⟨μ,hμ,hT,hy⟩ := h
  intro j
  refine ⟨?_,integral_relation hT hy j,strip_limit hT hy j⟩
  rw [← hy]
  exact integrated_bound (column_continuous D j) (fun x => by
    unfold column
    exact_mod_cast (x.property.1 0 j).1)

theorem encoding (D : Data) : IsCompact (space D) ∧
    (∀ k : ℤ, ∀ x ∈ space D, shift k x ∈ space D) ∧
    (∀ n z, accepts D n z = true ↔ ∃ x ∈ space D, capture n x z) ∧
    encoded D = body D := by
  exact ⟨compact D,fun _ _ h => shift_mem h _,occurrence D,Set.ext fun _ => ⟨within,realized⟩⟩

end
end ZeroSeminorm.Encoding
