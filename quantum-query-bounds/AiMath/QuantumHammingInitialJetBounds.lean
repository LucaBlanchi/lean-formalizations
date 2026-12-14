module

public import AiMath.QuantumHammingInitialJetFormula
public import AiMath.QuantumHammingConsistencyThirdBounds

@[expose] public section

open scoped ContDiff
namespace AiMath.Quantum.Hamming
noncomputable section

theorem initialProfileJet_two_abs_le_gap {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b|<n-2*x) (hf : ContDiffAt ℝ ∞ f x) :
    |initialProfileJet n b f 2 x|≤|deriv (deriv f) x|+
      2/interiorGap n b x*|deriv f x|+3/(interiorGap n b x)^2*|f x| := by
  let B := beta n b x
  let D := interiorGap n b x
  let B1 := deriv (beta n b) x
  let B2 := deriv (deriv (beta n b)) x
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hB : 0<B := beta_pos hr hb
  have hB1 : B≤1 := beta_le_one hr hb
  have hD : 0<D := interiorGap_pos hb
  have h1 : |B1|≤1/D := by
    calc
      _ ≤ B/D := beta_deriv_abs_le_gap hr hb
      _ ≤ _ := div_le_div_of_nonneg_right hB1 hD.le
  have h2 : |B2|≤4/D^2 := by
    calc
      _ ≤ 4*B/D^2 := beta_deriv_two_abs_le_gap hr hb
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg D)
        linarith
  have h1sq : B1^2≤1/D^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg B1) (by positivity : 0≤1/D)).2 h1
    simpa only [sq_abs,div_pow,one_pow] using hh
  have hB2 : B*|B2|≤4/D^2 := by
    calc
      _ ≤ 1*(4/D^2) := mul_le_mul hB1 h2 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hq : |B1^2/4+B*B2/2|≤3/D^2 := by
    calc
      _ ≤ |B1^2/4|+|B*B2/2| := abs_add_le _ _
      _ = B1^2/4+B*|B2|/2 := by simp [abs_div,abs_mul,abs_pow,abs_of_pos hB]
      _ ≤ _ := by
        have hpos : 0≤1/D^2 := by positivity
        ring_nf at h1sq hB2 hpos ⊢
        nlinarith only [h1sq,hB2,hpos]
  have hm : 2*B*|B1|≤2/D := by
    calc
      _ ≤ 2*1*(1/D) := by gcongr
      _ = _ := by ring
  have hBs : B^2≤1 := by nlinarith
  rw [initialProfileJet_two hb hf]
  change |B^2*deriv (deriv f) x+2*B*B1*deriv f x+(B1^2/4+B*B2/2)*f x|≤_
  calc
    _ ≤ |B^2*deriv (deriv f) x|+|2*B*B1*deriv f x|+
        |(B1^2/4+B*B2/2)*f x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = B^2*|deriv (deriv f) x|+(2*B*|B1|)*|deriv f x|+
        |B1^2/4+B*B2/2| * |f x| := by
      simp [abs_mul,abs_pow,abs_of_pos hB]
    _ ≤ 1*|deriv (deriv f) x|+(2/D)*|deriv f x|+(3/D^2)*|f x| := by
      gcongr
    _ = _ := by simp only [one_mul,D]

#print axioms initialProfileJet_two_abs_le_gap
end
end AiMath.Quantum.Hamming
