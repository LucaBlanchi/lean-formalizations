module

public import AiMath.LittlewoodPolynomialTree
public import AiMath.LittlewoodTreePaths
public import OdlyzkoPoonen.Probability.UniformTransport

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical
open OdlyzkoPoonen

/-- The probability is computed on all uniformly sampled reveal words,
including those which fail an earlier test. -/
theorem polynomialTree_probability_bound {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool)
    (ha : ∀ h : 0<d, a ⟨0,h⟩=true) (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (RevealIndex d e))
    (ho : ∀ j ∈ js, j.val ∉ T → FixedOdd a b j.val)
    (u : Fin d → Bool) (v : Fin e → Bool) :
    uniformProbability (fun w : Fin (js.map (revealCap T)).length → Fin 16 =>
      follows (polynomialTree a b T rpl rph rql rqh js u v) w) ≤
      ((js.map (revealCap T)).prod : ℝ) / (16:ℝ)^js.length := by
  have hc : (Finset.univ.filter (fun w : Fin (js.map (revealCap T)).length → Fin 16 =>
      follows (polynomialTree a b T rpl rph rql rqh js u v) w)).card ≤
      (js.map (revealCap T)).prod := by
    rw [← Fintype.card_subtype, follows_card]
    exact polynomialTree_count_fixed_parity a b ha hb T rpl rph rql rqh js ho u v
  unfold uniformProbability
  simp only [Fintype.card_fun, Fintype.card_fin, List.length_map, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- Exceptional steps cancel out of the probability denominator. Every
other reveal contributes exactly the factor 3/4 to the bound. -/
theorem revealCap_ratio {d e : ℕ} (T : Finset ℕ) (js : List (RevealIndex d e)) :
    ((js.map (revealCap T)).prod : ℝ) / (16:ℝ)^js.length =
      (3/4:ℝ)^(js.filter (fun j => j.val ∉ T)).length := by
  induction js with
  | nil => norm_num
  | cons j js ih =>
    rw [List.map_cons, List.prod_cons, Nat.cast_mul, List.length_cons, pow_succ]
    by_cases hj : j.val ∈ T
    · have hfilter : (j::js).filter (fun l => l.val ∉ T) =
          js.filter (fun l => l.val ∉ T) := by simp [hj]
      rw [hfilter]
      simp only [revealCap, hj, reduceIte]
      rw [← ih]
      field_simp
      ring
    · have hfilter : (j::js).filter (fun l => l.val ∉ T) =
          j::js.filter (fun l => l.val ∉ T) := by simp [hj]
      rw [hfilter, List.length_cons]
      simp only [revealCap, hj, reduceIte]
      rw [pow_succ, ← ih]
      field_simp
      ring

/-- The resulting exponential bound counts only the tested reveals. -/
theorem polynomialTree_probability_three_quarters {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool)
    (ha : ∀ h : 0<d, a ⟨0,h⟩=true) (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (RevealIndex d e))
    (ho : ∀ j ∈ js, j.val ∉ T → FixedOdd a b j.val)
    (u : Fin d → Bool) (v : Fin e → Bool) :
    uniformProbability (fun w : Fin (js.map (revealCap T)).length → Fin 16 =>
      follows (polynomialTree a b T rpl rph rql rqh js u v) w) ≤
      (3/4:ℝ)^(js.filter (fun j => j.val ∉ T)).length := by
  rw [← revealCap_ratio]
  exact polynomialTree_probability_bound a b ha hb T rpl rph rql rqh js ho u v

#print axioms polynomialTree_probability_three_quarters
#print axioms polynomialTree_probability_bound
#print axioms revealCap_ratio
end AiMath.Littlewood
