module

public import AiMath.QuantumBentPolar
public import AiMath.QuantumConvolutionAutocorrelation

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Classical OdlyzkoPoonen

theorem bentAverage_fintype_congr {α : Type*} (I J : Fintype α) (f : α → ℝ) :
    @uniformAverage α I f=@uniformAverage α J f := by
  have h : I=J := Subsingleton.elim I J
  cases h
  rfl

theorem binaryCharacter_mean_nonzero {a : ZMod 2} (ha : a≠0) :
    uniformAverage (fun b : Bool => binaryCharacter (boolField b*a))=0 := by
  have hc : a=0 ∨ a=1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with h0 | rfl
  · exact (ha h0).elim
  · norm_num [uniformAverage,boolField]

/-- Every nonzero derivative of the actual symmetric quadratic sign is
balanced on the complete Boolean cube. -/
theorem symmetricBentSign_average_derivative {n : ℕ} (hn : Even n) (z : Cube n)
    (hz : z≠fun _ => false) :
    uniformAverage (fun x => symmetricBentSign x*symmetricBentSign (cubeTranslate z x))=0 := by
  simp_rw [symmetricBentSign_derivative]
  have he : uniformAverage (fun x : Cube n => symmetricBentSign z * ∏ i : Fin n,
      binaryCharacter (boolField (x i)*((∑ j,boolField (z j))+boolField (z i))))=
      symmetricBentSign z * uniformAverage (fun x : Cube n => ∏ i : Fin n,
      binaryCharacter (boolField (x i)*((∑ j,boolField (z j))+boolField (z i)))) := by
    unfold uniformAverage
    rw [←Finset.mul_sum]
    ring
  have hprod := product_uniformAverage (fun (i : Fin n) (b : Bool) =>
    binaryCharacter (boolField b*((∑ j,boolField (z j))+boolField (z i))))
  have hprod' : uniformAverage (fun x : Cube n => ∏ i : Fin n,
      binaryCharacter (boolField (x i)*((∑ j,boolField (z j))+boolField (z i))))=
      ∏ i : Fin n, uniformAverage (fun b : Bool =>
        binaryCharacter (boolField b*((∑ j,boolField (z j))+boolField (z i)))) :=
    (bentAverage_fintype_congr _ _ _).trans hprod
  rw [he,hprod']
  obtain ⟨i,hi⟩ := symmetricPolar_nondegenerate hn z hz
  have hm := binaryCharacter_mean_nonzero hi
  have hp : (∏ i : Fin n, uniformAverage (fun b : Bool =>
      binaryCharacter (boolField b*((∑ j,boolField (z j))+boolField (z i)))))=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hm
  rw [hp,mul_zero]

theorem symmetricBentSign_autocorrelation {n : ℕ} (hn : Even n) (z : Cube n) :
    realAutocorrelation (@symmetricBentSign n) z=if z=(fun _ => false) then 1 else 0 := by
  by_cases hz : z=fun _ => false
  · subst z
    have he (x : Cube n) : cubeTranslate (fun _ : Fin n => false) x=x := by
      funext i; simp [cubeTranslate]
    simp only [realAutocorrelation,he,if_pos rfl]
    have hs (x : Cube n) : symmetricBentSign x*symmetricBentSign x=1 := by
      simpa only [pow_two] using symmetricBentSign_sq x
    simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_pi,Fintype.card_bool,
      Finset.prod_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    simp
  · rw [if_neg hz]
    have h := symmetricBentSign_average_derivative hn z hz
    simpa [realAutocorrelation,uniformAverage,Fintype.card_pi,Fintype.card_bool,div_eq_mul_inv,mul_comm] using h

/-- Flat Walsh spectrum of the explicit symmetric quadratic example. -/
theorem symmetricBentSign_fourier_flat {n : ℕ} (hn : Even n) (T : Finset (Fin n)) :
    (fourier (@symmetricBentSign n) T)^2=1/(2:ℝ)^n := by
  have hrepr : realAutocorrelation (@symmetricBentSign n)=
      ∑ S : Finset (Fin n), (fourier (@symmetricBentSign n) S)^2 • walsh S := by
    funext z
    simpa using realAutocorrelation_fourier (@symmetricBentSign n) z
  have he : fourier (realAutocorrelation (@symmetricBentSign n)) T=
      (fourier (@symmetricBentSign n) T)^2 := by
    change fourierLinear T (realAutocorrelation (@symmetricBentSign n))=_
    rw [hrepr,map_sum]
    simp [fourierLinear,fourier_walsh]
  rw [←he]
  simp [fourier,symmetricBentSign_autocorrelation hn,walsh,bitSign]

#print axioms symmetricBentSign_average_derivative
#print axioms symmetricBentSign_fourier_flat
end AiMath.Quantum
