module

public import AiMath.QuantumHammingInitialJetBounds

@[expose] public section

open scoped ContDiff
namespace AiMath.Quantum.Hamming
noncomputable section

theorem initialProfileJet_three_abs_le_gap {n b x : ℝ} {f : ℝ → ℝ}
    (hb : |b|<n-2*x) (hf : ContDiff ℝ ∞ f) :
    |initialProfileJet n b f 3 x|≤|deriv (deriv (deriv f)) x|+
      5/interiorGap n b x*|deriv (deriv f) x|+
      16/(interiorGap n b x)^2*|deriv f x|+23/(interiorGap n b x)^3*|f x| := by
  let B := beta n b x
  let D := interiorGap n b x
  let B1 := deriv (beta n b) x
  let B2 := deriv (deriv (beta n b)) x
  let B3 := deriv (deriv (deriv (beta n b))) x
  have hr : 0<n-2*x := (abs_nonneg b).trans_lt hb
  have hB : 0<B := beta_pos hr hb
  have hB1 : B≤1 := beta_le_one hr hb
  have hD : 0<D := interiorGap_pos hb
  have h1 : |B1|≤1/D :=
    (beta_deriv_abs_le_gap hr hb).trans (div_le_div_of_nonneg_right hB1 hD.le)
  have h2 : |B2|≤4/D^2 := by
    refine (beta_deriv_two_abs_le_gap hr hb).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg D)
    linarith
  have h3 : |B3|≤24/D^3 := by
    refine (beta_deriv_three_abs_le_gap hr hb).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity : 0≤D^3)
    linarith
  have hBs : B^2≤1 := by nlinarith
  have hBc : B^3≤1 := by
    have hh := mul_le_mul hB1 hBs (sq_nonneg B) (by norm_num : (0:ℝ)≤1)
    nlinarith only [hh]
  have h1sq : B1^2≤1/D^2 := by
    simpa only [sq_abs,div_pow,one_pow] using
      (sq_le_sq₀ (abs_nonneg B1) (by positivity : 0≤1/D)).2 h1
  have h1cube : |B1|^3≤1/D^3 := by
    calc
      _ ≤ (1/D)^3 := by gcongr
      _ = _ := by ring
  have h12 : B*|B1| *|B2|≤4/D^3 := by
    calc
      _ ≤ 1*(1/D)*(4/D^2) := by gcongr
      _ = _ := by ring
  have hB12 : B*B1^2≤1/D^2 := by
    calc
      _ ≤ 1*(1/D^2) := mul_le_mul hB1 h1sq (sq_nonneg _) (by norm_num)
      _ = _ := by ring
  have hB22 : B^2*|B2|≤4/D^2 :=
    (mul_le_mul hBs h2 (abs_nonneg _) (by norm_num)).trans (by simp)
  have hB23 : B^2*|B3|≤24/D^3 :=
    (mul_le_mul hBs h3 (abs_nonneg _) (by norm_num)).trans (by simp)
  have hq1 : |(13/4:ℝ)*B*B1^2+(5/2:ℝ)*B^2*B2|≤16/D^2 := by
    calc
      _ ≤ |(13/4:ℝ)*B*B1^2|+|(5/2:ℝ)*B^2*B2| := abs_add_le _ _
      _ = (13/4:ℝ)*(B*B1^2)+(5/2:ℝ)*(B^2*|B2|) := by
        simp [abs_mul,abs_pow,abs_of_pos hB] <;> ring
      _ ≤ _ := by
        have hpos : 0≤1/D^2 := by positivity
        ring_nf at hB12 hB22 hpos ⊢
        nlinarith only [hB12,hB22,hpos]
  have hq0 : |B1^3/8+(5/4:ℝ)*B*B1*B2+B^2*B3/2|≤23/D^3 := by
    calc
      _ ≤ |B1^3/8|+|(5/4:ℝ)*B*B1*B2|+|B^2*B3/2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |B1|^3/8+(5/4:ℝ)*(B*|B1| *|B2|)+(B^2*|B3|)/2 := by
        simp [abs_div,abs_mul,abs_pow,abs_of_pos hB] <;> ring
      _ ≤ _ := by
        have hpos : 0≤1/D^3 := by positivity
        ring_nf at h1cube h12 hB23 hpos ⊢
        nlinarith only [h1cube,h12,hB23,hpos]
  have hq2 : (9/2:ℝ)*B^2*|B1|≤5/D := by
    calc
      _ ≤ (9/2:ℝ)*1*(1/D) := by gcongr
      _ ≤ _ := by
        have hpos : 0≤1/D := by positivity
        ring_nf at hpos ⊢
        linarith only [hpos]
  rw [initialProfileJet_three hb hf]
  change |-B^3*deriv (deriv (deriv f)) x-
    (9/2:ℝ)*B^2*B1*deriv (deriv f) x-
    ((13/4:ℝ)*B*B1^2+(5/2:ℝ)*B^2*B2)*deriv f x-
    (B1^3/8+(5/4:ℝ)*B*B1*B2+B^2*B3/2)*f x|≤_
  calc
    _ ≤ |-B^3*deriv (deriv (deriv f)) x|+
      |(9/2:ℝ)*B^2*B1*deriv (deriv f) x|+
      |((13/4:ℝ)*B*B1^2+(5/2:ℝ)*B^2*B2)*deriv f x|+
      |(B1^3/8+(5/4:ℝ)*B*B1*B2+B^2*B3/2)*f x| :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
    _ = B^3*|deriv (deriv (deriv f)) x|+
      ((9/2:ℝ)*B^2*|B1|)*|deriv (deriv f) x|+
      |(13/4:ℝ)*B*B1^2+(5/2:ℝ)*B^2*B2| * |deriv f x|+
      |B1^3/8+(5/4:ℝ)*B*B1*B2+B^2*B3/2| * |f x| := by
        norm_num [abs_mul,abs_pow,abs_neg,abs_div,abs_of_pos hB] <;> ring
    _ ≤ 1*|deriv (deriv (deriv f)) x|+(5/D)*|deriv (deriv f) x|+
      (16/D^2)*|deriv f x|+(23/D^3)*|f x| := by gcongr
    _ = _ := by simp only [one_mul,D]

#print axioms initialProfileJet_three_abs_le_gap
end
end AiMath.Quantum.Hamming
