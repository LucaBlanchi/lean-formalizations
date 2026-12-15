module

public import Matrices.SylvesterPairs
public import Matrices.SylvesterPolynomial
public import Matrices.BlockBall

@[expose] public section


namespace Matrices
open MeasureTheory
open scoped ENNReal

theorem linear_class_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Γ : AddSubgroup E} [Countable Γ]
    {s : Set E} (hs : IsAddFundamentalDomain Γ s μ) (F : E →ₗ[ℝ] E)
    (hF : LinearMap.det F ≠ 0) (z : E) {K : Set E} (hK : MeasurableSet K) :
    (∫⁻ x in s, ∑' a : Γ, K.indicator (fun _ => (1 : ℝ≥0∞)) (z + F (a.val + x)) ∂μ) =
      ENNReal.ofReal (|LinearMap.det F|⁻¹) * μ K := by
  let S := F ⁻¹' ((z + ·) ⁻¹' K)
  have he : MeasurableSet S :=
    (hK.preimage (measurable_const_add z)).preimage F.continuous_of_finiteDimensional.measurable
  have hf : Measurable (S.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator he
  have H := lintegral_periodize hs hf
  rw [lintegral_indicator_one he] at H
  refine H.trans ?_
  unfold S
  rw [Measure.addHaar_preimage_linearMap μ hF,abs_inv,measure_preimage_add]

variable {k l : ℕ}

theorem sylvester_det (B : Matrix (Fin k) (Fin k) ℝ) (C : Matrix (Fin l) (Fin l) ℝ) :
    LinearMap.det (sylvester B C) = (sylvesterMatrix B C).det := by
  let e : Matrix (Fin k) (Fin l) ℝ ≃ₗ[ℝ] (Fin l × Fin k → ℝ) := matrix_vec_equiv
  have he : e.toLinearMap ∘ₗ sylvester B C ∘ₗ e.symm.toLinearMap =
      Matrix.toLin' (sylvesterMatrix B C) := by
    apply LinearMap.ext
    intro v
    obtain ⟨X,rfl⟩ := e.surjective v
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      Matrix.toLin'_apply]
    exact (sylvesterMatrix_apply B C X).symm
  rw [← LinearMap.det_conj (sylvester B C) e,he,LinearMap.det_toLin']

open scoped Matrix.Norms.Elementwise in
theorem sylvester_class_average {B R : Matrix (Fin k) (Fin k) ℝ}
    {C S : Matrix (Fin l) (Fin l) ℝ}
    (hF : (sylvesterMatrix B C).det ≠ 0) (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (z : Matrix (Fin k) (Fin l) ℝ) {L : ℝ} (hL : 0 < L) :
    (∫⁻ X in matrixCube (Fin k) (Fin l), ∑' a : Matrix (Fin k) (Fin l) ℤ,
      {A : Matrix (Fin k) (Fin l) ℝ | frob A ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
       (R * (z + sylvester B C (a.map (Int.cast : ℤ → ℝ) + X)) * S)
      ∂matrixVolume (Fin k) (Fin l)) =
      ENNReal.ofReal (|(sylvesterMatrix B C).det|⁻¹) *
        (ENNReal.ofReal ((|R.det| ^ l * |S.det| ^ k)⁻¹) *
        (ENNReal.ofReal L ^ (k*l) * matrixVolume (Fin k) (Fin l) {X | frob X ≤ 1})) := by
  let hb : BorelSpace (Matrix (Fin k) (Fin l) ℝ) :=
    inferInstanceAs (BorelSpace (Fin k → Fin l → ℝ))
  have hμ : (matrixVolume (Fin k) (Fin l)).IsAddHaarMeasure := matrixVolume_isAddHaarMeasure _ _
  have hs := exactCell_fundamental (matrixCube_exact (Fin k) (Fin l))
    (matrixCube_measurable _ _) (matrixVolume _ _)
  have hm := (matrix_transport R S).continuous_of_finiteDimensional.measurable
  have H := @linear_class_average (Matrix (Fin k) (Fin l) ℝ) _ _ _ _ hb _ hμ _ _ _ hs (sylvester B C) (by rwa [sylvester_det]) z _
    ((measurable_frob_ball _ _ L).preimage hm)
  rw [sylvester_det,matrix_transport_preimage _ hR hS,frob_volume _ _ hL,
    Fintype.card_fin,Fintype.card_fin] at H
  refine Eq.trans ?_ H
  apply lintegral_congr
  intro X
  exact (tsum_integralBlock (fun a =>
    {A : Matrix (Fin k) (Fin l) ℝ | frob A ≤ L}.indicator (fun _ => (1 : ℝ≥0∞))
    (R * (z + sylvester B C (a + X)) * S))).symm
end Matrices

namespace Matrices
open Matrix
variable {k l : ℕ}

private theorem sylvester_entry_product {i j m : ℕ}
    (X : Matrix (Fin i) (Fin m) ℤ) (Y : Matrix (Fin m) (Fin j) ℤ)
    {A B : ℕ} (hX : ∀ a b, (X a b).natAbs ≤ A) (hY : ∀ a b, (Y a b).natAbs ≤ B)
    (a : Fin i) (b : Fin j) : |(X * Y) a b| ≤ m*((A:ℤ)*B) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (A:ℤ)*B := Finset.sum_le_sum fun p _ => by
      rw [abs_mul]
      have hx := hX a p
      have hy := hY p b
      exact mul_le_mul (by rw [← Int.natCast_natAbs]; exact_mod_cast hx) (by rw [← Int.natCast_natAbs]; exact_mod_cast hy) (abs_nonneg _) (by positivity)
    _ = _ := by simp

/-- Representatives of small order have uniformly bounded entries.
Reduce a preimage X of dZ modulo d, bypassing inversion of the real operator. -/
theorem sylvester_representative {u : ShiftPair k l} {L : ℕ} (hu : pairBox L u)
    {d : ℕ} (hd : 0 < d) {Z X : Matrix (Fin k) (Fin l) ℤ}
    (hX : X * u.2 - u.1 * X = d • Z) :
    ∃ z a : Matrix (Fin k) (Fin l) ℤ, Z = z + (a * u.2 - u.1 * a) ∧
      (∀ i j, (z i j).natAbs ≤ (k+l)*L) ∧
      ∃ Y : Matrix (Fin k) (Fin l) ℤ, Y * u.2 - u.1 * Y = d • z := by
  let a := Matrix.of fun i j => X i j / (d:ℤ)
  let Y := X - d • a
  let z := Z - (a*u.2-u.1*a)
  have he : Y * u.2 - u.1 * Y = d • z := by
    unfold Y z
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_sub,
      ← hX]
    abel
  have hY (i j) : (Y i j).natAbs ≤ d := by
    simp only [Y,a,Matrix.sub_apply,Matrix.smul_apply,Matrix.of_apply,nsmul_eq_mul]
    rw [← Int.emod_def]
    have := Int.emod_nonneg (X i j) (by omega : (d:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (X i j) (by omega : (0:ℤ) < d)
    omega
  refine ⟨z,a,(sub_add_cancel _ _).symm,?_,Y,he⟩
  intro i j
  apply (Nat.cast_le (α := ℤ)).mp
  rw [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_add]
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<d by omega)
  calc
    _ = |(d • z) i j| := by rw [Matrix.smul_apply,nsmul_eq_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg d)]
    _ ≤ |(Y*u.2) i j| + |(u.1*Y) i j| := by rw [← he,Matrix.sub_apply]; exact abs_sub _ _
    _ ≤ l*((d:ℤ)*L) + k*((L:ℤ)*d) := add_le_add
      (sylvester_entry_product _ _ hY hu.2 i j) (sylvester_entry_product _ _ hu.1 hY i j)
    _ = _ := by ring

end Matrices
