module

public import AiMath.LittlewoodCyclotomicProductCount
public import AiMath.LittlewoodRemainderEvent
public import OdlyzkoPoonen.Probability.FiniteSetUnion
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- The fixed-divisor probability on the actual sign model, without a
large-degree restriction. -/
theorem sign_fixed_divisor_probability (N : ℕ) (H : ℤ[X]) (hdeg : H.natDegree≤N) :
    uniformProbability (fun v : Fin N → Bool => H ∣ signPolynomial v)≤(1/2:ℝ)^H.natDegree := by
  have hr := (Rat.cast_le (K:=ℝ)).mpr (fixed_divisor_probability N H hdeg)
  push_cast at hr
  have hp : uniformProbability (fun v : Fin N → Bool => H ∣ signPolynomial v)≤1/(2:ℝ)^H.natDegree := by
    simpa [uniformProbability,Fintype.card_subtype] using hr
  apply hp.trans_eq
  rw [div_pow,one_pow]

noncomputable def cyclotomicCountConstant : ℝ :=
  Real.exp (totientWeightBound (3/4)/(1-(3/4:ℝ)))

theorem cyclotomicCountConstant_pos : 0<cyclotomicCountConstant := Real.exp_pos _

/-- Degree-h products, with all multiplicities, cost only one geometrically
decreasing term after the divisor probability is included. -/
theorem cyclotomic_exact_divisor_probability (N h : ℕ) (hh : h≤N) :
    uniformProbability (fun v : Fin N → Bool =>
      ∃ H : CyclotomicExactDegreeFamily h, H.val ∣ signPolynomial v) ≤
        cyclotomicCountConstant*(2/3:ℝ)^h := by
  letI := cyclotomicExactFamilyFintype h
  calc
    _ ≤ ∑ H : CyclotomicExactDegreeFamily h, uniformProbability (fun v : Fin N → Bool => H.val ∣ signPolynomial v) :=
      uniformProbability_exists_le_sum _
    _ ≤ ∑ _H : CyclotomicExactDegreeFamily h, (1/2:ℝ)^h := by
      apply Finset.sum_le_sum
      intro H _
      have hb := sign_fixed_divisor_probability N H.val (by rw [H.property.2]; exact hh)
      simpa only [H.property.2] using hb
    _ = (Nat.card (CyclotomicExactDegreeFamily h):ℝ)*(1/2:ℝ)^h := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ = ((Nat.card (CyclotomicExactDegreeFamily h):ℝ)*(3/4:ℝ)^h)*(2/3:ℝ)^h := by
      rw [mul_assoc,← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (cyclotomic_exact_weighted_count h (3/4) (by norm_num) (by norm_num)) (by positivity)

/-- Uniform in both the ambient degree and the cutoff L. The proof does not
use randomness of reduction modulo two. -/
theorem cyclotomic_product_degree_tail_bound (N L : ℕ) :
    uniformProbability (fun v : Fin N → Bool => HasLargeCyclotomicProductDivisor L (signPolynomial v)) ≤
      (3*cyclotomicCountConstant)*Real.exp (-(L:ℝ)/3) := by
  have hK := cyclotomicCountConstant_pos
  let E := fun (h : ℕ) (v : Fin N → Bool) => ∃ H : CyclotomicExactDegreeFamily h, H.val ∣ signPolynomial v
  have hgeom : (∑ h∈Finset.Icc L N, (2/3:ℝ)^h)≤3*(2/3:ℝ)^L := by
    have hs : Finset.Icc L N=Finset.Ico L (N+1) := by ext j; simp only [Finset.mem_Icc,Finset.mem_Ico]; omega
    rw [hs]
    have he := geom_sum_Ico_le_of_lt_one (m:=L) (n:=N+1) (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)<1)
    norm_num at he ⊢
    convert he using 1; ring
  have hrate : (2/3:ℝ)^L≤Real.exp (-(L:ℝ)/3) := by
    have hb : (2/3:ℝ)≤Real.exp (-(1/3:ℝ)) := by
      have he := Real.add_one_le_exp (-(1/3:ℝ))
      linarith
    calc
      _ ≤ (Real.exp (-(1/3:ℝ)))^L := pow_le_pow_left₀ (by norm_num) hb L
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    _ ≤ uniformProbability (fun v => ∃ h∈Finset.Icc L N, E h v) := by
      apply uniformProbability_mono
      rintro v ⟨Φ,hΦ,hΦP,hlarge⟩
      have hΦdeg : Φ.natDegree≤N := by
        have hd := natDegree_le_of_dvd hΦP (signPolynomial_monic v).ne_zero
        rwa [signPolynomial_natDegree] at hd
      exact ⟨Φ.natDegree,Finset.mem_Icc.mpr ⟨hlarge,hΦdeg⟩,⟨Φ,hΦ,rfl⟩,hΦP⟩
    _ ≤ ∑ h∈Finset.Icc L N, uniformProbability (E h) := uniformProbability_exists_mem_le_sum _ _
    _ ≤ ∑ h∈Finset.Icc L N, cyclotomicCountConstant*(2/3:ℝ)^h :=
      Finset.sum_le_sum (fun h hh => cyclotomic_exact_divisor_probability N h (Finset.mem_Icc.mp hh).2)
    _ = cyclotomicCountConstant*(∑ h∈Finset.Icc L N, (2/3:ℝ)^h) := (Finset.mul_sum _ _ _).symm
    _ ≤ cyclotomicCountConstant*(3*(2/3:ℝ)^L) :=
      mul_le_mul_of_nonneg_left hgeom cyclotomicCountConstant_pos.le
    _ = (3*cyclotomicCountConstant)*(2/3:ℝ)^L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrate (by positivity : 0≤3*cyclotomicCountConstant)

#print axioms cyclotomic_product_degree_tail_bound
end AiMath.Littlewood
