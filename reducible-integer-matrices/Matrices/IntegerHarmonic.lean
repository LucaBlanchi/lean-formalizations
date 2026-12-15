module

public import Matrices.LineSieve
public import Matrices.IntegerMinimum
public import Matrices.IntegerOrthogonal

@[expose] public section


namespace Matrices
open Finset
noncomputable section

theorem integer_harmonic_bound {n : ℕ} (hn : 2 ≤ n)
    (V : Finset (Fin n → ℤ)) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ v ∈ V, v ≠ 0 ∧ ‖euclideanIntVector v‖ ≤ R) :
    ∑ v ∈ V, ‖euclideanIntVector v‖⁻¹ ≤ 4*5^n*R^(n-1) := by
  classical
  have hnorm (v : Fin n → ℤ) (h0 : v ≠ 0) : 1 ≤ ‖euclideanIntVector v‖ := by
    apply euclidean_integer_minimum
    · change euclideanCoordinates n (euclideanIntVector v) ∈ realIntegerLattice n
      rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
      exact mem_realIntegerLattice.mpr ⟨v,rfl⟩
    intro he
    apply h0
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) he
    have hi' : (v i:ℝ)=0 := by simpa only [euclideanIntVector_apply,PiLp.zero_apply] using hi
    exact Int.cast_eq_zero.mp hi'
  induction ha : ⌊R⌋₊ using Nat.strong_induction_on generalizing V R with
  | h a ih =>
    rcases lt_or_ge R 1 with hr|hr
    · have he : V=∅ := eq_empty_iff_forall_notMem.mpr
        (fun v hm => hr.not_ge ((hnorm v (hv v hm).1).trans (hv v hm).2))
      rw [he,sum_empty]
      positivity
    have hp : 0 < R := zero_lt_one.trans_le hr
    have hc : (V.card:ℝ) ≤ (5*R)^n := int_vector_shell_card hr V
      (fun v hm => (hv v hm).2.trans (by linarith))
    have he := Nat.sub_add_cancel (show 1 ≤ n by omega)
    rcases le_or_gt R 2 with ht|ht
    · have hs : ∑ v ∈ V, ‖euclideanIntVector v‖⁻¹ ≤ (V.card:ℝ) := by
        simpa using sum_le_sum (s := V) (fun v hm => inv_le_one_of_one_le₀ (hnorm v (hv v hm).1))
      refine hs.trans (hc.trans ?_)
      rw [mul_pow,show R^n=R^(n-1)*R by rw [← pow_succ,he]]
      calc
        _ ≤ (5:ℝ)^n*(R^(n-1)*2) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (5:ℝ)^n by positivity) (pow_nonneg hR (n-1))]
    have hi : ⌊R/2⌋₊ < a := by
      have h₁ := Nat.floor_le (show 0 ≤ R/2 by positivity)
      have h₂ := Nat.lt_floor_add_one R
      rw [ha] at h₂
      exact_mod_cast (show (⌊R/2⌋₊:ℝ)<a by linarith)
    let L := V.filter (fun v => ‖euclideanIntVector v‖ ≤ R/2)
    let U := V.filter (fun v => ¬ ‖euclideanIntVector v‖ ≤ R/2)
    have hl := ih _ hi L (R := R/2) (by positivity) (fun v hm =>
      ⟨(hv v (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩) rfl
    have hu : ∑ v ∈ U, ‖euclideanIntVector v‖⁻¹ ≤ 2*5^n*R^(n-1) := by
      have hs : ∑ v ∈ U, ‖euclideanIntVector v‖⁻¹ ≤ (U.card:ℝ)*(2/R) := by
        calc
          _ ≤ ∑ _v ∈ U, 2/R := sum_le_sum (fun v hm => by
            have hv' := lt_of_not_ge (mem_filter.mp hm).2
            have hb : (R/2)⁻¹ = 2/R := by field_simp
            rw [← hb]
            exact (inv_le_inv₀ (lt_trans (by positivity : 0 < R/2) hv') (by positivity)).mpr hv'.le)
          _ = _ := by simp
      have hcard : (U.card:ℝ) ≤ (5*R)^n :=
        (Nat.cast_le.mpr (card_filter_le _ _)).trans hc
      refine hs.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_)
      rw [mul_pow,show R^n=R^(n-1)*R by rw [← pow_succ,he]]
      field_simp
    have hs : (∑ v ∈ L, ‖euclideanIntVector v‖⁻¹)+(∑ v ∈ U, ‖euclideanIntVector v‖⁻¹)=
        ∑ v ∈ V, ‖euclideanIntVector v‖⁻¹ := sum_filter_add_sum_filter_not _ _ _
    have hf : (R/2)^(n-1) ≤ R^(n-1)/2 := by
      rw [div_pow]
      apply div_le_div_of_nonneg_left (pow_nonneg hR _) (by norm_num)
      exact le_self_pow₀ (by norm_num) (by omega)
    rw [← hs]
    nlinarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*(5:ℝ)^n by positivity)]

end
end Matrices
