module

public import OdlyzkoPoonen.Arithmetic.TotientOrder
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

namespace AiMath.Littlewood
open OdlyzkoPoonen
open scoped BigOperators Classical

/-- A coarse uniform bound for the multiplicity of a totient value. -/
theorem totient_fiber_card (M d : ℕ) :
    ((Finset.Icc 1 M).filter (fun k => k.totient=d)).card≤2*d^2+1 := by
  apply (Finset.card_le_card (s:=((Finset.Icc 1 M).filter (fun k => k.totient=d)))
    (t:=Finset.range (2*d^2+1)) ?_).trans_eq (Finset.card_range _)
  intro k hk
  have hb := order_le_two_totient_sq k
  rw [(Finset.mem_filter.mp hk).2] at hb
  exact Finset.mem_range.mpr (by omega)

/-- The summable majorant controlling the full cyclotomic Euler product. -/
theorem summable_totient_majorant (t : ℝ) (ht : 0≤t) (ht1 : t<1) :
    Summable (fun d : ℕ => (2*(d:ℝ)^2+1)*t^d) := by
  have hn : ‖t‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg ht]; exact ht1
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 2 hn
  have h₀ := summable_geometric_of_norm_lt_one hn
  convert (h₂.mul_left (2:ℝ)).add h₀ using 1
  funext d
  ring

noncomputable def totientWeightBound (t : ℝ) : ℝ :=
  ∑' d : ℕ, (2*(d:ℝ)^2+1)*t^d

/-- Uniform in the order cutoff M; the bound includes all positive orders,
not just orders appearing in one chosen polynomial. -/
theorem sum_totient_weight_le (M : ℕ) (t : ℝ) (ht : 0≤t) (ht1 : t<1) :
    ∑ k∈Finset.Icc 1 M, t^k.totient ≤ totientWeightBound t := by
  let S := Finset.Icc 1 M
  let D := S.image Nat.totient
  have he := Finset.sum_fiberwise_of_maps_to' (s:=S) (t:=D) (g:=Nat.totient)
    (fun k hk => Finset.mem_image_of_mem Nat.totient hk) (fun d => t^d)
  simp only [Finset.sum_const,nsmul_eq_mul] at he
  calc
    _ = ∑ d∈D, ((S.filter (fun k => k.totient=d)).card:ℝ)*t^d := he.symm
    _ ≤ ∑ d∈D, (2*(d:ℝ)^2+1)*t^d := by
      apply Finset.sum_le_sum
      intro d _hd
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht d)
      exact_mod_cast totient_fiber_card M d
    _ ≤ _ := (summable_totient_majorant t ht ht1).sum_le_tsum D (fun d _ => by positivity)

#print axioms sum_totient_weight_le
end AiMath.Littlewood
