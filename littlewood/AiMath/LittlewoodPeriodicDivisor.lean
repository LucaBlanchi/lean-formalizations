module

public import AiMath.LittlewoodResidueSignUniqueness
public import AiMath.LittlewoodSignWordCoordinates
public import OdlyzkoPoonen.Probability.PeriodicDivisorBound

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/-- For sign samples with fixed endpoint sign, periodic divisibility still
uniquely determines the low residue sums. The binary words themselves need
not be divisible by the periodic divisor. -/
theorem endpoint_sign_periodic_residue_uniqueness {m k : ℕ} {f : ℤ[X]}
    (hk : 0<k) (hf : f.Monic) (hperiod : f ∣ X^k-1)
    (s : Bool) (v w : Fin m → Bool)
    (hv : f ∣ endpointSignPolynomial s v) (hw : f ∣ endpointSignPolynomial s w)
    (hhigh : ∀ r : Fin k, f.natDegree≤r.val →
      (wordResiduePolynomial k v).coeff r.val=(wordResiduePolynomial k w).coeff r.val) :
    wordResiduePolynomial k v=wordResiduePolynomial k w := by
  have hscaled : f ∣ C (-2)*(wordPolynomial v-wordPolynomial w) := by
    rw [← endpointSignPolynomial_difference s v w]
    exact dvd_sub hv hw
  have hd := monic_dvd_of_C_mul hf (-2) (by norm_num) hscaled
  have hres : f ∣ wordResiduePolynomial k v-wordResiduePolynomial k w := by
    have hvres := dvd_trans hperiod (wordPolynomial_sub_residue_dvd k v)
    have hwres := dvd_trans hperiod (wordPolynomial_sub_residue_dvd k w)
    have he : wordResiduePolynomial k v-wordResiduePolynomial k w=
        (wordPolynomial v-wordPolynomial w)-
          ((wordPolynomial v-wordResiduePolynomial k v)-
            (wordPolynomial w-wordResiduePolynomial k w)) := by ring
    rw [he]
    exact dvd_sub hd (dvd_sub hvres hwres)
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_degree_lt hres
  rw [degree_eq_natDegree hf.ne_zero,degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sub]
  by_cases hik : i<k
  · exact sub_eq_zero.mpr (hhigh ⟨i,hik⟩ hi)
  · rw [coeff_wordResiduePolynomial_above hk v (by omega),
      coeff_wordResiduePolynomial_above hk w (by omega),sub_self]

/-- Uniform in the fixed constant sign; the exponent is the full divisor
 degree, so products of distinct cyclotomic polynomials are included. -/
theorem endpoint_sign_periodic_divisor_bound (m : ℕ) {k : ℕ} {f : ℤ[X]}
    (hk : 0<k) (hf : f.Monic) (hperiod : f ∣ X^k-1) (s : Bool) :
    uniformProbability (fun w : Fin m → Bool => f ∣ endpointSignPolynomial s w)≤
      (4/Real.sqrt (((m:ℝ)+1)/k))^f.natDegree := by
  have hdegree : f.natDegree≤k := by
    have hz : (X^k-1 : ℤ[X])≠0 := by
      simpa only [C_1] using X_pow_sub_C_ne_zero (R:=ℤ) hk 1
    simpa only [← C_1,natDegree_X_pow_sub_C] using natDegree_le_of_dvd hperiod hz
  let α := fun r : Fin k => {i : Fin m // residueIndex hk i=r} → Bool
  let e : (Fin m → Bool) ≃ (∀ r,α r) := groupWordEquiv (residueIndex hk)
  let E := fun w : ∀ r,α r => f ∣ endpointSignPolynomial s (e.symm w)
  let c : ℝ := 4/Real.sqrt (((m:ℝ)+1)/k)
  have hunique (v w : ∀ r,α r) (hv : E v) (hw : E w)
      (hhigh : ∀ r : Fin k, ¬r.val<f.natDegree → v r=w r) :
      ∀ r : Fin k, r.val<f.natDegree →
        residueBlockCoefficient m hk r (v r)=residueBlockCoefficient m hk r (w r) := by
    have hpoly := endpoint_sign_periodic_residue_uniqueness hk hf hperiod s
      (e.symm v) (e.symm w) hv hw (fun r hr => by
        change (wordResiduePolynomial k ((groupWordEquiv (residueIndex hk)).symm v)).coeff r.val=
          (wordResiduePolynomial k ((groupWordEquiv (residueIndex hk)).symm w)).coeff r.val
        rw [coeff_wordResiduePolynomial_grouped,coeff_wordResiduePolynomial_grouped,
          hhigh r (by omega)])
    intro r _
    have heq := congrArg (fun p : ℤ[X] => p.coeff r.val) hpoly
    simpa only [e,coeff_wordResiduePolynomial_grouped] using heq
  calc
    _ = uniformProbability E :=
      (uniformProbability_equiv e.symm (fun w : Fin m → Bool => f ∣ endpointSignPolynomial s w)).symm
    _ ≤ ∏ r : {r : Fin k // r.val<f.natDegree},c := by
      convert uniformProbability_selected_coordinates_le
        (fun r : Fin k => r.val<f.natDegree) E
        (fun r => residueBlockCoefficient m hk r) (fun _ => c)
        (fun _ _ => by dsimp [c]; positivity)
        (fun r _ z => uniformProbability_residueBlockCoefficient_le m hk r z) hunique using 1
      congr 2
      exact Subsingleton.elim _ _
    _ = _ := by
      let er : {r : Fin k // r.val<f.natDegree} ≃ Fin f.natDegree :=
        { toFun := fun r => ⟨r.val.val,r.property⟩
          invFun := fun r => ⟨⟨r.val,lt_of_lt_of_le r.isLt hdegree⟩,r.isLt⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_congr er,Fintype.card_fin]

/-- The residue-block estimate on the original N independent signs, with
its monic leading coefficient unchanged. -/
theorem sign_periodic_divisor_bound {N k : ℕ} (hN : 1≤N) {f : ℤ[X]}
    (hk : 0<k) (hf : f.Monic) (hperiod : f ∣ X^k-1) :
    uniformProbability (fun v : Fin N → Bool => f ∣ signPolynomial v)≤
      (4/Real.sqrt ((N:ℝ)/k))^f.natDegree := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show 1+m=m+1 by omega,uniformProbability_endpoint_sign_split]
  apply uniformAverage_le
  intro s
  simpa only [Nat.cast_add,Nat.cast_one] using endpoint_sign_periodic_divisor_bound m hk hf hperiod s

#print axioms sign_periodic_divisor_bound
end AiMath.Littlewood
