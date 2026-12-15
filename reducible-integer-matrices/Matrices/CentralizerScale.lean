module

public import Matrices.AdelicAdditiveArchScalar
public import Matrices.CentralizerNormalized

@[expose] public section

namespace Matrices
open NumberField NumberField.InfinitePlace MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem centralizer_positive_scalar (K : Type*) [Field K] [NumberField K]
    {t : ℝ} (ht : 0 < t) : ∃ z : (AdeleRing (𝓞 K) K)ˣ, adelicScalarModule z = t := by
  let R : ℝ := t ^ ((Module.finrank ℚ K : ℝ)⁻¹)
  have hR : 0 < R := Real.rpow_pos_of_pos ht _
  let a : mixedEmbedding.mixedSpace K := (fun _ => R, fun _ => (R:ℂ))
  let a' : mixedEmbedding.mixedSpace K := (fun _ => R⁻¹, fun _ => (R:ℂ)⁻¹)
  have haa' : a * a' = 1 := by ext <;> simp [a,a',hR.ne']
  let e := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  let z : (AdeleRing (𝓞 K) K)ˣ := {
    val := (e a,1)
    inv := (e a',1)
    val_inv := by apply Prod.ext;change e a * e a' = 1;rw [← map_mul,haa',map_one];exact one_mul _
    inv_val := by apply Prod.ext;change e a' * e a = 1;rw [mul_comm,← map_mul,haa',map_one];exact one_mul _ }
  have hz : (additiveArchUnit z).val = a :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply a
  refine ⟨z,?_⟩
  rw [additiveScalar_arch z ⟨1,map_one _⟩ ⟨1,map_one _⟩,hz]
  simp only [additiveArchWeight,a,Real.norm_eq_abs,Complex.norm_real,abs_of_pos hR,
    Finset.prod_const, Finset.card_univ, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le]
  have hr : R ^ Module.finrank ℚ K = t :=
    Real.rpow_inv_natCast_pow ht.le (Module.finrank_pos.ne')
  rw [←card_add_two_mul_card_eq_rank,pow_add,pow_mul] at hr
  exact hr

theorem centralizer_positive_scale (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ∃ g : AdelicGL K n, adelicAdditiveModule g = t := by
  obtain ⟨z,hz⟩ := centralizer_positive_scalar K ht
  let u := fun i : Fin n => if i = ⟨0,hn⟩ then z else 1
  refine ⟨additiveDiag u,?_⟩
  have hh : Matrix.GeneralLinearGroup.det (additiveDiag u) = ∏ i, u i := by
    apply Units.ext
    change (Matrix.diagonal (fun i => (u i).val)).det = _
    simp [Matrix.det_diagonal]
  rw [adelicAdditiveModule_diagonal,hh]
  simpa [u] using hz
theorem centralizerBand_shift {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n) (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure]
    {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    centralizerBandVolume K n μ (u*t) (v*t) = centralizerBandVolume K n μ u v := by
  obtain ⟨g,hg⟩ := centralizer_positive_scale K hn ht
  have := adelicGL_right μ
  let D := (fun x => x * g) ⁻¹' adelicPrincipalDomain K n
  have hd : IsFundamentalDomain (principalGL (𝓞 K) K n) D μ := by
    refine IsFundamentalDomain.mk'
      ((adelicPrincipalDomain_measurable K n).preimage
      (measurable_id.mul measurable_const)).nullMeasurableSet ?_
    intro x
    have hh : ∀ a : principalGL (𝓞 K) K n, a • x ∈ D ↔ a • (x*g) ∈ adelicPrincipalDomain K n := by
      intro a
      change a.val * x * g ∈ adelicPrincipalDomain K n ↔ a.val * (x*g) ∈ adelicPrincipalDomain K n
      rw [mul_assoc]
    simp_rw [hh]
    exact adelicPrincipalDomain_exact K n (x*g)
  rw [centralizerBandVolume_eq K n μ (adelicPrincipalDomain_fundamental K n μ),
    centralizerBandVolume_eq K n μ hd,← measure_preimage_mul_right μ g]
  apply congrArg μ
  ext x
  change x * g ∈ adelicPrincipalDomain K n ∧
    u*t ≤ adelicAdditiveModule (x*g) ∧ adelicAdditiveModule (x*g) < v*t ↔
    x * g ∈ adelicPrincipalDomain K n ∧ u ≤ adelicAdditiveModule x ∧ adelicAdditiveModule x < v
  rw [map_mul,hg,mul_le_mul_iff_left₀ ht,mul_lt_mul_iff_left₀ ht]

theorem centralizerBand_dyadic {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n) (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure]
    {t : ℝ} (ht : 0 < t) (j : ℕ) :
    centralizerBandVolume K n μ t (2^j*t) = j * centralizerBandVolume K n μ 1 2 := by
  induction j with
  | zero =>
    rw [centralizerBandVolume_eq K n μ (adelicPrincipalDomain_fundamental K n μ)]
    simp [show {g : AdelicGL K n | t ≤ adelicAdditiveModule g ∧ adelicAdditiveModule g < t}
      = ∅ by ext g; simp]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← ih]
    have h : 0 < (2:ℝ)^j*t := by positivity
    rw [←centralizerBand_shift hn μ h 1 2,one_mul,pow_succ',mul_assoc]
    simp only [centralizerBandVolume_eq K n μ (adelicPrincipalDomain_fundamental K n μ)]
    let A := fun u v : ℝ => adelicPrincipalDomain K n ∩
      {g : AdelicGL K n | u ≤ adelicAdditiveModule g ∧ adelicAdditiveModule g < v}
    have hd : Disjoint (A t (2^j*t)) (A (2^j*t) (2*(2^j*t))) := by
      exact Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.2.not_ge h₂.2.1
    rw [← measure_union hd ((adelicPrincipalDomain_measurable K n).inter (adelicAdditiveModule_band _ _))]
    apply congrArg μ
    have hh : t ≤ 2^j*t := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    ext g
    simp only [A,Set.mem_inter_iff,Set.mem_ofPred,Set.mem_union]
    grind

theorem centralizerBand_closed_bound {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n) (μ : Measure (AdelicGL K n)) [μ.IsHaarMeasure]
    {T B : ℝ} (hT : 2 ≤ T) (hB : 0 ≤ B) :
    μ (adelicPrincipalDomain K n ∩
        {g | adelicAdditiveModule g ∈ Set.Icc (T^(-B)) (T^B)}) ≤
      ENNReal.ofReal ((2*B+1)/Real.log 2 * Real.log T) * centralizerBandVolume K n μ 1 2 := by
  have ht : 0 < T := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlT := Real.log_le_log (by norm_num) hT
  let j := ⌊(2*B*Real.log T)/Real.log 2⌋₊+1
  have hh : T^B < 2^j*T^(-B) := by
    have h := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (2*B*Real.log T / Real.log 2))
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow ht,Real.log_rpow ht]
    unfold j
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have hj : (j:ℝ≥0∞) ≤ ENNReal.ofReal ((2*B+1)/Real.log 2 * Real.log T) := by
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    unfold j
    rw [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div]
    have hl' : 0 < Real.log T := hl.trans_le hlT
    apply (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2*B*Real.log T / Real.log 2)) 1).trans
    conv_lhs => rhs; rw [← div_self hl.ne']
    rw [← add_div]
    gcongr
    linarith
  apply le_trans _ (mul_le_mul_left hj _)
  rw [← centralizerBand_dyadic hn μ (by positivity : 0 < T^(-B)) j,
    centralizerBandVolume_eq K n μ (adelicPrincipalDomain_fundamental K n μ)]
  exact measure_mono fun _ h => ⟨h.1,h.2.1,h.2.2.trans_lt hh⟩

end
end Matrices
