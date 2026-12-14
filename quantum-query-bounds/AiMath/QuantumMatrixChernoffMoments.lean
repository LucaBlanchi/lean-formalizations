module

public import AiMath.QuantumMatrixChernoffRademacher
public import AiMath.QuantumMatrixSpectralBias

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators MatrixOrder
open Matrix OdlyzkoPoonen
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
 theorem signMatrixSum_hermitian (A : ι → Matrix κ κ ℝ)
    (hA : ∀ i, (A i).IsHermitian) (w : ι → Bool) :
    (signMatrixSum A w).IsHermitian := by
  unfold signMatrixSum
  change (∑ i, fairSign (w i) • A i).conjTranspose = _
  simp only [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.conjTranspose_smul,star_trivial,(hA i).eq]

 theorem hermitian_even_power_psd (X : Matrix κ κ ℝ) (hX : X.IsHermitian) (k : ℕ) :
    (X^(2*k)).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (X^k)
  have he : (X^k).conjTranspose = X^k := (hX.pow k).eq
  rw [he,← pow_add] at h
  simpa [two_mul] using h

omit [DecidableEq ι] in
/-- The variance hypothesis is an ordinary PSD bound on the actual matrix sum. -/
theorem variance_trace_even_bound (A : ι → Matrix κ κ ℝ) (γ : ℝ)
    (hvar : (γ • (1:Matrix κ κ ℝ)-(∑ i, (A i)^2)).PosSemidef)
    (X : Matrix κ κ ℝ) (hX : X.IsHermitian) (k : ℕ) :
    (∑ i, trace ((A i)^2*X^(2*k))) ≤ γ * trace (X^(2*k)) := by
  have h := psd_product_trace_nonneg _ _ hvar (hermitian_even_power_psd X hX k)
  rw [sub_mul,smul_mul,one_mul,Finset.sum_mul,trace_sub,trace_smul,trace_sum] at h
  exact sub_nonneg.mp h

/-- Matrix Rademacher moments from the exact resampling identity and the
polynomial trace mean-value inequality. -/
theorem signMatrixSum_trace_moment_step (A : ι → Matrix κ κ ℝ)
    (hA : ∀ i, (A i).IsHermitian) (γ : ℝ)
    (hvar : (γ • (1:Matrix κ κ ℝ)-(∑ i, (A i)^2)).PosSemidef) (k : ℕ) :
    uniformAverage (fun w : ι → Bool => trace ((signMatrixSum A w)^(2*k+2))) ≤
      (2*k+1:ℝ)*γ * uniformAverage (fun w : ι → Bool => trace ((signMatrixSum A w)^(2*k))) := by
  let X := signMatrixSum A
  let c : ℝ := (2*k+1:ℝ)/2
  have hbound (i : ι) (w : ι → Bool) := hermitian_trace_odd_mean_value
    (X w) (X (signCoordinateFlip i w)) (signMatrixSum_hermitian A hA w)
    (signMatrixSum_hermitian A hA _) k
  have hd (i : ι) (w : ι → Bool) :
      (X w-X (signCoordinateFlip i w))^2 = (4:ℝ) • (A i)^2 := by
    rw [show X = signMatrixSum A from rfl,signMatrixSum_difference]
    simp only [pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [show (2*fairSign (w i))*(2*fairSign (w i)) = (4:ℝ) by nlinarith [fairSign_sq (w i)]]
  have hi (i : ι) :
      uniformAverage (fun w : ι → Bool =>
        trace ((X w-X (signCoordinateFlip i w))*((X w)^(2*k+1)-(X (signCoordinateFlip i w))^(2*k+1)))) ≤
      (4*(2*k+1):ℝ)*uniformAverage (fun w => trace ((A i)^2*(X w)^(2*k))) := by
    have hb := uniformAverage_mono (hbound i)
    simp_rw [hd,smul_mul,trace_smul,mul_add,trace_add,smul_eq_mul] at hb
    rw [uniformAverage_const_mul,uniformAverage_const_mul,uniformAverage_add] at hb
    have he := uniformAverage_equiv (signCoordinateFlip i)
      (fun w => trace ((A i)^2*(X w)^(2*k)))
    rw [he] at hb
    nlinarith [hb]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  rw [trace_exchangeable_identity] at hh
  simp only [← Finset.mul_sum,← uniformAverage_sum] at hh
  have hb : uniformAverage (fun w : ι → Bool => ∑ i, trace ((A i)^2*(X w)^(2*k))) ≤
      γ * uniformAverage (fun w => trace ((X w)^(2*k))) := by
    rw [← uniformAverage_const_mul]
    exact uniformAverage_mono (fun w => variance_trace_even_bound A γ hvar (X w)
      (signMatrixSum_hermitian A hA w) k)
  have hc : 0 ≤ (2*k+1:ℝ) := by positivity
  have hh' := mul_le_mul_of_nonneg_left hb (show 0 ≤ (4*(2*k+1):ℝ) by positivity)
  nlinarith [hh,hh']

/-- A coarse trace-moment estimate with explicit dimension and variance factors. -/
theorem signMatrixSum_trace_moment_bound (A : ι → Matrix κ κ ℝ)
    (hA : ∀ i, (A i).IsHermitian) (γ : ℝ) (hγ : 0≤γ)
    (hvar : (γ • (1:Matrix κ κ ℝ)-(∑ i, (A i)^2)).PosSemidef) (p : ℕ) :
    uniformAverage (fun w : ι → Bool => trace ((signMatrixSum A w)^(2*p))) ≤
      (Fintype.card κ:ℝ)*(2*p*γ)^p := by
  have aux (r : ℕ) (hr : r≤p) :
      uniformAverage (fun w : ι → Bool => trace ((signMatrixSum A w)^(2*r))) ≤
        (Fintype.card κ:ℝ)*(2*p*γ)^r := by
    induction r with
    | zero =>
      simp only [mul_zero,pow_zero,trace_one,mul_one]
      simp [uniformAverage]
    | succ r ih =>
      have hrp : r≤p := by omega
      have hm : (2*r+1:ℝ)*γ ≤ 2*p*γ := by
        apply mul_le_mul_of_nonneg_right _ hγ
        have ht : 2*r+1 ≤ 2*p := by omega
        exact_mod_cast ht
      calc
        _ ≤ (2*r+1:ℝ)*γ*uniformAverage (fun w : ι → Bool => trace ((signMatrixSum A w)^(2*r))) := by
          simpa only [Nat.mul_succ] using signMatrixSum_trace_moment_step A hA γ hvar r
        _ ≤ (2*r+1:ℝ)*γ*((Fintype.card κ:ℝ)*(2*p*γ)^r) :=
          mul_le_mul_of_nonneg_left (ih hrp) (by positivity)
        _ ≤ (2*p*γ)*((Fintype.card κ:ℝ)*(2*p*γ)^r) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by rw [pow_succ]; ring
  exact aux p le_rfl

#print axioms signMatrixSum_trace_moment_step
#print axioms signMatrixSum_trace_moment_bound
end AiMath.Quantum
