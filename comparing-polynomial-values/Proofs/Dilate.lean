module

public import Proofs.Quartic

/-! Composition with a dilation of Q. In coefficient i the top-degree
summand has scaling exponent 4d−i. Every other nonzero summand has
strictly smaller exponent. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

lemma composition (f : ℤ[X]) (h : ℤ) (i : ℕ) :
    (f.comp (Q.scaleRoots h)).coeff i =
      ∑ j ∈ range (f.natDegree+1), (f.coeff j * (Q^j).coeff i) * h^(j*4-i) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp,finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [mul_comp,C_comp,pow_comp,X_comp,←pow_scaleRoots_of_isReduced,coeff_C_mul,
      coeff_scaleRoots,natDegree_pow,q4.2.1,mul_assoc]

lemma eventually_thick_coeff {f : ℤ[X]} (deg : 2 ≤ f.natDegree) (lead : 0 < f.leadingCoeff)
    {i : ℕ} (hi : i ≤ f.natDegree*4) :
    ∀ᶠ h : ℕ in atTop, 0 < (f.comp (Q.scaleRoots (h:ℤ))).coeff i := by
  let d := f.natDegree
  let c := fun j => f.coeff j * (Q^j).coeff i
  have pos : 0 < c d := mul_pos lead (thick_pow d deg i (by rw [natDegree_pow,q4.2.1]; exact hi))
  let C := ∑ j ∈ range d, |c j|
  filter_upwards [eventually_gt_atTop C.toNat] with h hh
  have hp : (1:ℤ) ≤ h := by omega
  rw [composition,sum_range_succ]
  change 0 < (∑ j ∈ range d, c j * (h:ℤ)^(j*4-i)) + c d * (h:ℤ)^(d*4-i)
  have cut (j : ℕ) (hj : j * 4 < i) : c j = 0 := by
    unfold c
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,q4.2.1]; exact hj :
      (Q^j).natDegree < i),mul_zero]
  change i ≤ d*4 at hi
  rcases hi.eq_or_lt with rfl|hi
  · rw [sum_eq_zero (fun j hj => by rw [cut j (by have := mem_range.mp hj;omega),zero_mul])]
    simpa
  let H := (h:ℤ)^(d*4-i-1)
  have lower : -(C*H) ≤ ∑ j ∈ range d, c j * (h:ℤ)^(j*4-i) := by
    unfold C
    rw [Finset.sum_mul,←Finset.sum_neg_distrib]
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    apply neg_le.mpr
    rw [←neg_mul]
    exact mul_le_mul (neg_le_abs _) (pow_le_pow_right₀ hp (show j*4-i ≤ d*4-i-1 by omega))
      (by positivity) (abs_nonneg _)
  have hl : C*H < c d * (h:ℤ)^(d*4-i) := by
    have e : (h:ℤ)^(d*4-i) = (h:ℤ)*H := by
      unfold H; rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    rw [e,←mul_assoc]
    exact mul_lt_mul_of_pos_right (by nlinarith [show C < h by omega]) (by unfold H; positivity)
  linarith

lemma eventually_thick {f : ℤ[X]} (deg : 2 ≤ f.natDegree) (lead : 0 < f.leadingCoeff) :
    ∀ᶠ h : ℕ in atTop, Thick (f.comp (Q.scaleRoots (h:ℤ))) := by
  have e : ∀ᶠ h : ℕ in atTop, ∀ i ∈ range (f.natDegree*4+1),
      0 < (f.comp (Q.scaleRoots (h:ℤ))).coeff i :=
    (eventually_all_finset _).mpr fun i hi =>
      eventually_thick_coeff deg lead (Nat.lt_succ_iff.mp (mem_range.mp hi))
  filter_upwards [e] with h hh
  intro i hi
  rw [natDegree_comp,natDegree_scaleRoots,q4.2.1] at hi
  exact hh _ (mem_range.mpr (by omega))
end PolyPowers
