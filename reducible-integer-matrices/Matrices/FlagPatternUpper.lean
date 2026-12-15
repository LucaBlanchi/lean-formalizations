module

public import Matrices.FlagRepresentative
public import Matrices.ConjugateEncoding
public import Matrices.FlagPrefixHeight
public import Matrices.ConjugateFrobBound
public import Matrices.RepresentativeConjugation
public import Matrices.IntegerIncidenceAverage
public import Matrices.PatternUpper

@[expose] public section


namespace Matrices
open Matrix Module Real MeasureTheory Polynomial Filter
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ}

private theorem flag_encoding (d : Fin r → ℕ) :
    let m := flagSizes d
    let n := ∑ i, m i
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ} {G : OrderedSquare m ℝ},
      2 ≤ T → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∀ A : OrderedSquare m ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
        HasPattern m (A.map (Int.castRingHom ℚ)).charpoly false →
        ∃ γ : GL (Fin n) ℤ,
          let H := G * (integralGLMap _ γ).val
          let M := (γ⁻¹).val * A * γ.val
          qrUpper H ∈ flagReductionDomain d T B D ∧
          frob (H * M.map Int.cast * H⁻¹) ≤ 4 * (n : ℝ)^3 * T ∧ validFlagData m M := by
  intro m n
  obtain ⟨B,D,hB,hD,hr⟩ := adapted_flag_representative d (one_le_flagHeightConstant n) (n^2)
  refine ⟨B,D,hB,hD,?_⟩
  rintro T G hT hu h hi A hA ⟨f,hf,hc,he⟩
  have ht : 1 ≤ T := by linarith
  let W := flagKernel (A.map (Int.castRingHom ℚ)).toLin' f
  have hp := flag_prefix_height (zero_le_one.trans ht) hA (fun j => (hf j).1) hc he
  have hd (j : ℕ) : finrank ℚ (W j) = ∑ i with i.val < j, m i := by
    simpa only [fun i => (hf i).2.1] using (hp j).1
  have hh (i : Fin r) : rationalHeight (W i.val) ≤ flagHeightConstant n * T^(n^2) := by
    let s := ∑ j : Fin r with j.val < i.val, (f j).natDegree
    have hs : s ≤ n := by
      rw [show s = finrank ℚ (W i.val) from (hp i.val).1.symm]
      simpa using (W i.val).finrank_le
    exact (hp i.val).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (show s * (n-s) ≤ n^2 by
        rw [sq]; exact Nat.mul_le_mul hs (Nat.sub_le _ _)))
      (zero_le_one.trans (one_le_flagHeightConstant n)))
  obtain ⟨γ,hq,hs⟩ := hr W (flagKernel_mono _ _) hd hT hh hu h hi
  refine ⟨γ,hq,?_,flag_coprime_conjugate m A γ f hs hc⟩
  have eq := integer_representative_conjugation hu.unit γ A
  exact (congrArg frob eq).le.trans (averaging_conjugate_norm G (A.map (Int.castRingHom ℝ))
    (zero_le_one.trans ht) h hi hA)

private theorem flag_pointwise {d : Fin r → ℕ} (b : Body) {T L B D : ℝ}
    (G : OrderedSquare (flagSizes d) ℝ)
    (henc : ∀ A : OrderedSquare (flagSizes d) ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
      HasPattern (flagSizes d) (A.map (Int.castRingHom ℚ)).charpoly false →
      ∃ γ : GL (Fin (∑ i, flagSizes d i)) ℤ,
        let H := G * (integralGLMap _ γ).val
        let M := (γ⁻¹).val * A * γ.val
        qrUpper H ∈ flagReductionDomain d T B D ∧
        frob (H * M.map Int.cast * H⁻¹) ≤ L ∧ validFlagData (flagSizes d) M) :
    (patternCount (∑ i, flagSizes d i) (flagSizes d) b T false : ℝ≥0∞) ≤
      ∑' γ : GL (Fin (∑ i, flagSizes d i)) ℤ, (qrUpper ⁻¹' flagReductionDomain d T B D).indicator
        (flagCountFin (flagSizes d) L) (G * (integralGLMap _ γ).val) := by
  classical
  let m := flagSizes d
  let n := ∑ i, m i
  let s := family b T (fun A : Mat n => HasPattern m A.charpoly false)
  have hl (i : s) : ∃ Z : OrderedSquare m ℤ, Z.map (Int.castRingHom ℚ) = i.val ∧
      ∀ j k, |(Z j k : ℝ)| ≤ T := by
    choose z hz hb using (mem_family.mp i.property).1.1
    exact ⟨Matrix.of z,Matrix.ext fun j k => (hz j k).symm,hb⟩
  choose A ha hb using hl
  have hi : Function.Injective A := by
    intro i j h
    apply Subtype.ext
    rw [← ha i, ← ha j, h]
  have hs (i : s) : HasPattern m ((A i).map (Int.castRingHom ℚ)).charpoly false := by
    rw [ha i]
    exact (mem_family.mp i.property).2
  choose γ hd hv using fun i : s => henc (A i) (hb i) (hs i)
  have he := conjugate_encoding_injective A hi γ
  change (s.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.univ.image γ))
  have hsum := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image γ)
    (fun _ hi => Finset.mem_image_of_mem γ hi) (fun _ => (1 : ℝ≥0∞))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at hsum
  rw [← hsum]
  apply Finset.sum_le_sum
  intro g hg
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
  rw [Set.indicator_of_mem (show G * (integralGLMap _ (γ i)).val ∈
    qrUpper ⁻¹' flagReductionDomain d T B D from hd i)]
  let F := Finset.univ.filter fun j => γ j = γ i
  let M := fun j : F => ((γ j.val)⁻¹).val * A j.val * (γ j.val).val
  have hg (j : F) : γ j.val = γ i := (Finset.mem_filter.mp j.property).2
  have hm : Function.Injective M := by
    intro j j' heq
    exact Subtype.ext (he (Prod.ext ((hg j).trans (hg j').symm) heq))
  change (F.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  refine flagCountFin_card_le m _ M hm ?_ (fun j => (hv j.val).2)
  intro j
  rw [← hg j]
  exact (hv j.val).1

theorem patternCount_upper (d : Fin (r+1) → ℕ) (b : Body) :
    let m := flagSizes d
    let n := ∑ i, m i
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
    (patternCount n m b T false : ℝ) ≤ C * T^(n^2-crossDegree m) * (log T)^r := by
  intro m n
  let c := 4 * (n : ℝ)^3
  have hn : 0 < n := (show 0 < m 0 from Nat.succ_pos _).trans_le
    (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,D,hB,hD,henc⟩ := flag_encoding d
  obtain ⟨C,hC,hupper⟩ := flag_integral_upper d hc hB hD
  obtain ⟨Ω,_,_,hp,hf,hΩ,hav⟩ := integer_incidence_average n
  let v := matrixVolume (Fin n) (Fin n) Ω
  have hv : 0 < v.toReal := ENNReal.toReal_pos hp.ne' hf
  refine ⟨C / v.toReal, div_pos hC hv, ?_⟩
  intro T hT
  let S := qrUpper ⁻¹' flagReductionDomain d T B D
  have hs : MeasurableSet S := (flagReductionDomain_measurable _ _ _ _).preimage measurable_qrUpper
  have ht : 1 ≤ T := by linarith
  have h := hav (c := (patternCount n m b T false : ℝ≥0∞)) hs
    (measurable_flagCountFin m (c*T)) (fun G hG =>
      flag_pointwise (d := d) b G (henc hT (hΩ G hG).1 (hΩ G hG).2.1 (hΩ G hG).2.2))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans (hupper ht))
  have ht' := log_nonneg ht
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact (le_div_iff₀ hv).mpr hr

theorem patternUpper (n : ℕ) (b : Body) : PatternUpper n b := by
  intro r hr k hk hs
  cases r with
  | zero => omega
  | succ r =>
    let d := fun i => k i - 1
    have he : k = flagSizes d := funext fun i => (Nat.sub_add_cancel (hk i)).symm
    subst n
    rw [he]
    obtain ⟨C,hC,h⟩ := patternCount_upper d b
    refine ⟨C,hC.le,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℝ)] with T hT
    exact h hT

end
end Matrices
