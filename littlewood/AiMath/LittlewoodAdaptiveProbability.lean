module

public import AiMath.LittlewoodAdaptivePaths
public import AiMath.LittlewoodSmallPolynomialTree
public import OdlyzkoPoonen.Probability.UniformTransport

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- The probability statement on the full product of two-bit choices. -/
theorem adaptive_full_word_probability {m : ℕ} (t : Exposure m) (hv : Valid t) (r : ℕ) :
    uniformProbability (fun w : Fin m → Fin 4 => followsExposure t w ∧ r≤activeCountExposure t w) ≤
      (1/2:ℝ)^r := by
  have h : (2:ℝ)^r *
      (Fintype.card {w : Fin m → Fin 4 // followsExposure t w ∧ r≤activeCountExposure t w} : ℝ) ≤
      (4:ℝ)^m := by exact_mod_cast adaptive_full_word_tail t hv r
  unfold uniformProbability
  rw [← Fintype.card_subtype]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [div_pow, one_pow, one_div_mul_eq_div]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [h]

/-- For the actual polynomial tree, acceptance and at least r active tests
have probability at most 2^(-r) before any outcome is conditioned upon. -/
theorem smallPolynomialTree_probability {e : ℕ} (f g : (ZMod 4)[X])
    (hf : f.coeff 0=1) (hg : g.coeff 0=1) (b : Fin e → Bool)
    (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (SmallRevealIndex e))
    (ho : ∀ j ∈ js, j.val ∉ T → ∀ v,
      OddResidues (smallRevealedProducts f g b v j.val j.property.1 j.property.2 (false,false)))
    (v : Fin e → Bool) (r : ℕ) :
    uniformProbability (fun w : Fin js.length → Fin 4 =>
      followsExposure (smallPolynomialTree f g b T rpl rph rql rqh js v) w ∧
      r≤activeCountExposure (smallPolynomialTree f g b T rpl rph rql rqh js v) w) ≤
      (1/2:ℝ)^r :=
  adaptive_full_word_probability _
    (smallPolynomialTree_valid f g hf hg b hb T rpl rph rql rqh js ho v) r

#print axioms adaptive_full_word_probability
#print axioms smallPolynomialTree_probability
end AiMath.Littlewood
