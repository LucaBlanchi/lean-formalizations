module

public import AiMath.LittlewoodSparseEvent
public import AiMath.LittlewoodSubexponentialDivisors
public import AiMath.LittlewoodSparseExponentialCount
public import OdlyzkoPoonen.Probability.FiniteBounds

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- The fixed-divisor estimate as a real probability, with a coarse uniform
exponential rate for every divisor of degree at least half the ambient degree. -/
theorem fixed_large_divisor_probability (N : ℕ) (H : ℤ[X])
    (hdeg : H.natDegree ≤ N) (hlarge : N ≤ 2*H.natDegree) :
    uniformProbability (fun v : Fin N → Bool => H ∣ signPolynomial v) ≤ Real.exp (-(N:ℝ)/4) := by
  have hc : (Fintype.card {v : Fin N → Bool // H ∣ signPolynomial v}:ℝ)/(2:ℝ)^N ≤
      1/(2:ℝ)^H.natDegree := by
    have hr := (Rat.cast_le (K:=ℝ)).mpr (fixed_divisor_probability N H hdeg)
    push_cast at hr
    exact hr
  have hp : uniformProbability (fun v : Fin N → Bool => H ∣ signPolynomial v) ≤
      1/(2:ℝ)^H.natDegree := by
    simpa [uniformProbability,Fintype.card_subtype] using hc
  apply hp.trans
  calc
    1/(2:ℝ)^H.natDegree = Real.exp (-(H.natDegree:ℝ)*Real.log 2) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]
      simp only [one_div]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
      have hr : (N:ℝ) ≤ 2*(H.natDegree:ℝ) := by exact_mod_cast hlarge
      have hh : (0:ℝ) ≤ H.natDegree := by positivity
      norm_num at hl
      nlinarith

abbrev NonzeroNormSparsePolynomial (N s : ℕ) :=
  {D : NormSparsePolynomial N s // D.val ≠ 0}

/-- The union over all sparse polynomials and all of their large monic
divisors. Zero is excluded before indexing divisors, so each fiber is finite. -/
theorem eventually_sparse_large_divisor_probability :
    ∃ N₀ : ℕ, ∀ N s : ℕ, N₀ ≤ N → 1024*s ≤ N →
      uniformProbability (fun v : Fin N → Bool =>
        HasSparseLargeDivisor N s (signPolynomial v)) ≤ Real.exp (1-(N:ℝ)/8) := by
  obtain ⟨N₀,hdivcount⟩ := uniform_subexponential_monic_divisor_count (1/16) (by norm_num)
  refine ⟨N₀,?_⟩
  intro N s hN hs
  let T := NonzeroNormSparsePolynomial N s
  let : (D : T) → Fintype (MonicDivisor D.val.val) :=
    fun D => Polynomial.fintypeSubtypeMonicDvd D.val.val D.property
  let W := (D : T) × MonicDivisor D.val.val
  let E : W → (Fin N → Bool) → Prop := fun w v =>
    N ≤ 2*w.2.val.natDegree ∧ w.2.val ∣ signPolynomial v
  have hw : ∀ w : W, uniformProbability (E w) ≤ Real.exp (-(N:ℝ)/4) := by
    intro w
    by_cases hlarge : N ≤ 2*w.2.val.natDegree
    · apply (uniformProbability_mono (fun _ h => h.2)).trans
      exact fixed_large_divisor_probability N w.2.val
        ((natDegree_le_of_dvd w.2.property.2 w.1.property).trans w.1.val.property.1) hlarge
    · have heq : E w = (fun _ => False) := by funext v; simp [E,hlarge]
      rw [heq,uniformProbability_false]
      positivity
  have hcardT : (Fintype.card T:ℝ) ≤ (Nat.card (NormSparsePolynomial N s):ℝ) := by
    have h := Fintype.card_le_of_injective (fun D : T => D.val) Subtype.val_injective
    simpa only [Nat.card_eq_fintype_card] using (show (Fintype.card T:ℝ) ≤
      (Fintype.card (NormSparsePolynomial N s):ℝ) by exact_mod_cast h)
  have hcardW : (Fintype.card W:ℝ) ≤ Real.exp (1+(N:ℝ)/8) := by
    change (Fintype.card ((D : T) × MonicDivisor D.val.val):ℝ) ≤ _
    rw [Fintype.card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑ _D : T, Real.exp ((N:ℝ)/16) := by
        apply Finset.sum_le_sum
        intro D _
        have h := hdivcount N hN D.val.val D.property D.val.property.1 D.val.property.2.1
        simpa only [Nat.card_eq_fintype_card,one_div_mul_eq_div] using h
      _ = (Fintype.card T:ℝ)*Real.exp ((N:ℝ)/16) := by simp
      _ ≤ Real.exp (1+(N:ℝ)/16)*Real.exp ((N:ℝ)/16) :=
        mul_le_mul_of_nonneg_right (hcardT.trans (norm_sparse_polynomial_count_small_support N s hs))
          (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ uniformProbability (fun v => ∃ w : W, E w v) := by
      apply uniformProbability_mono
      intro v hv
      obtain ⟨D,H,hD,hdeg,hnorm,hsupp,hH,hlarge,hHD,hHP⟩ := hv
      exact ⟨⟨⟨⟨D,hdeg,hnorm,hsupp⟩,hD⟩,⟨H,hH,hHD⟩⟩,hlarge,hHP⟩
    _ ≤ ∑ w : W, uniformProbability (E w) := uniformProbability_exists_le_sum E
    _ ≤ ∑ _w : W, Real.exp (-(N:ℝ)/4) := Finset.sum_le_sum (fun w _ => hw w)
    _ = (Fintype.card W:ℝ)*Real.exp (-(N:ℝ)/4) := by simp
    _ ≤ Real.exp (1+(N:ℝ)/8)*Real.exp (-(N:ℝ)/4) :=
      mul_le_mul_of_nonneg_right hcardW (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Manuscript Lemma 2.1 in the exact uniform sign model. All constants are
absolute; the finite-degree exception is absorbed in one positive prefactor. -/
theorem sparse_lemma_21 : SparseLemma21 := by
  obtain ⟨N₀,hN₀⟩ := eventually_sparse_large_divisor_probability
  refine ⟨1/1024,1/8,Real.exp (1+(N₀:ℝ)/8),by norm_num,by norm_num,Real.exp_pos _,?_⟩
  intro N
  have hs : 1024*⌊(1/1024:ℝ)*(N:ℝ)⌋₊ ≤ N := by
    have h := Nat.floor_le (show 0 ≤ (1/1024:ℝ)*(N:ℝ) by positivity)
    have hr : (1024:ℝ)*(⌊(1/1024:ℝ)*(N:ℝ)⌋₊:ℝ) ≤ N := by nlinarith
    exact_mod_cast hr
  by_cases hn : N₀ ≤ N
  · apply (hN₀ N _ hn hs).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hN0 : (0:ℝ) ≤ N₀ := by positivity
    nlinarith
  · apply (uniformProbability_le_one _).trans
    rw [← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hlt : (N:ℝ) ≤ N₀ := by exact_mod_cast (show N ≤ N₀ by omega)
    linarith

#print axioms sparse_lemma_21
end AiMath.Littlewood
