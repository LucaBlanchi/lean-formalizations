module

public import Matrices.CentralizerShort
public import Matrices.EulerCutoffLog
public import Matrices.LocalGLFactor
public import Matrices.LocalNormalizedHaar

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Filter
open scoped ENNReal NNReal Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem centralizer_residue_prime (v : HeightOneSpectrum (𝓞 K)) :
    Nat.Prime (ringChar (𝓞 K ⧸ v.asIdeal)) := CharP.prime_ringChar _

theorem centralizer_place_card (s : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ)
    (h : ∀ v ∈ s, ringChar (𝓞 K ⧸ v.asIdeal) = p) :
    s.card ≤ Module.finrank ℚ K := by
  rcases s.eq_empty_or_nonempty with hs|⟨v,hv⟩
  · simp [hs]
  have hp : 1 < p := h v hv ▸ (centralizer_residue_prime v).one_lt
  have hd : Ideal.span {(p : 𝓞 K)} ≤ ∏ w ∈ s, w.asIdeal := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ hij =>
      HeightOneSpectrum.isCoprime_of_ne i j hij)]
    refine le_iInf₂ fun w hw => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change (p:𝓞 K) ∈ w.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff (𝓞 K ⧸ w.asIdeal) (ringChar (𝓞 K ⧸ w.asIdeal)), h w hw]
  have hm := Ideal.absNorm_dvd_absNorm_of_le hd
  rw [map_prod,Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank] at hm
  apply (Nat.pow_le_pow_iff_right hp).mp
  apply le_trans _ (Nat.le_of_dvd (by positivity) hm)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun w hw => (h w hw).symm.le.trans (centralizer_residue_le w))

theorem centralizer_places_finite (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    {v : HeightOneSpectrum (𝓞 K) | (ringChar (𝓞 K ⧸ v.asIdeal):ℝ) ≤ X}.Finite := by
  have hf (p : ℕ) : {v : HeightOneSpectrum (𝓞 K) | ringChar (𝓞 K ⧸ v.asIdeal) = p}.Finite := by
    by_contra h
    obtain ⟨t,ht,htf,hc⟩ := Set.Infinite.exists_subset_ncard_eq h (Module.finrank ℚ K + 1)
    have hh := centralizer_place_card htf.toFinset p (fun v hv => ht (htf.mem_toFinset.mp hv))
    rw [← Set.ncard_eq_toFinset_card _ htf,hc] at hh
    omega
  apply (Set.finite_Iic ⌊X⌋₊).biUnion (fun p _ => hf p) |>.subset
  intro v hv
  exact Set.mem_biUnion (show ringChar (𝓞 K ⧸ v.asIdeal) ∈ Set.Iic ⌊X⌋₊ from Nat.le_floor hv) rfl

def centralizerPlaces (K : Type*) [Field K] [NumberField K] (X : ℝ) :
    Finset (HeightOneSpectrum (𝓞 K)) := (centralizer_places_finite K X).toFinset

@[simp] theorem mem_centralizerPlaces (v : HeightOneSpectrum (𝓞 K)) (X : ℝ) :
    v ∈ centralizerPlaces K X ↔ (ringChar (𝓞 K ⧸ v.asIdeal):ℝ) ≤ X :=
  Set.Finite.mem_toFinset _

end
end Matrices

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Filter
open scoped ENNReal NNReal Classical
noncomputable section

universe u

theorem centralizer_euler_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      (a : ℕ) (s : Finset (HeightOneSpectrum (𝓞 K))),
      (∀ v ∈ s, (ringChar (𝓞 K ⧸ v.asIdeal):ℝ) ≤ X) →
      ∏ v ∈ s, localGLFactor v.asIdeal.absNorm a ≤
        (2 * Real.log X)^(6 * (a * Module.finrank ℚ K)) := by
  filter_upwards [euler_cutoff_log_eventually] with X hX
  intro K _ _ a s hs
  let f (v : HeightOneSpectrum (𝓞 K)) := ringChar (𝓞 K ⧸ v.asIdeal)
  let F (p : ℕ) := (1-(p:ℝ)⁻¹)⁻¹
  have hp (p : ℕ) (h : p ∈ s.image f) : p.Prime ∧ (p:ℝ) ≤ X := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact ⟨centralizer_residue_prime v,hs v hv⟩
  have hf (p : ℕ) (h : p ∈ s.image f) : 1 ≤ F p := by
    have hu : (1:ℝ) < p := by exact_mod_cast (hp p h).1.one_lt
    apply (one_le_inv₀ (sub_pos.mpr ((inv_lt_one₀ (by linarith : 0 < (p:ℝ))).mpr hu))).mpr
    exact sub_le_self _ (by positivity)
  have he : 0 ≤ ∏ p ∈ s.image f, F p :=
    Finset.prod_nonneg (fun p h => zero_le_one.trans (hf _ h))
  rw [pow_mul]
  apply le_trans _ (pow_le_pow_left₀ he (hX _ hp) _)
  rw [← Finset.prod_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi),
    ←Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro p _
    apply Finset.prod_nonneg
    intro v _
    exact (inv_pos.mpr (localGLMass_pos (additiveNorm_gt v) a)).le
  intro p h
  let t := s.filter (fun v => f v = p)
  have ht (w) (hw : w ∈ t) : f w = p := (Finset.mem_filter.mp hw).2
  calc
    _ ≤ ∏ _v ∈ t, (F p)^a := by
      apply Finset.prod_le_prod₀
      · intro w _
        exact (inv_pos.mpr (localGLMass_pos (additiveNorm_gt w) a)).le
      intro w hw
      exact localGLFactor_prime_le (hp p h).1.two_le
        ((ht w hw).symm.le.trans (centralizer_residue_le w)) a
    _ ≤ _ := by
      rw [Finset.prod_const,←pow_mul]
      exact pow_le_pow_right₀ (hf p h) (Nat.mul_le_mul_left _ (centralizer_place_card t p ht))

theorem centralizer_correction_eq (q : ℕ) (hq : 2 ≤ q) :
    localResidueCorrection q = ENNReal.ofReal (localGLFactor q 1) := by
  have hh : localGLFactor q 1 = (q:ℝ) * ((q-1:ℕ):ℝ)⁻¹ := by
    have hu : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    simp [localGLFactor,localGLMass,Nat.cast_sub (show 1 ≤ q by omega)]
    rw [←div_eq_mul_inv,←inv_div]
    congr 1
    field_simp
  rw [hh,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos
    (by exact_mod_cast (show 0 < q - 1 by omega)),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  rfl

theorem centralizer_correction_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ (K : Type u) [Field K] [NumberField K]
      (s : Finset (HeightOneSpectrum (𝓞 K))),
      (∀ v ∈ s, (ringChar (𝓞 K ⧸ v.asIdeal):ℝ) ≤ X) →
      ∏ v ∈ s, localResidueCorrection v.asIdeal.absNorm ≤
        ENNReal.ofReal ((2 * Real.log X)^(6 * Module.finrank ℚ K)) := by
  filter_upwards [centralizer_euler_eventually.{u}] with X hX
  intro K _ _ s hs
  have he := hX K 1 s hs
  rw [one_mul] at he
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal he)
  rw [ENNReal.ofReal_prod_of_nonneg (f:=fun v : HeightOneSpectrum (𝓞 K) => localGLFactor v.asIdeal.absNorm 1) (fun v _ => (inv_pos.mpr
    (localGLMass_pos (additiveNorm_gt v) 1)).le)]
  exact Finset.prod_congr rfl fun v _ => centralizer_correction_eq _ (additiveNorm_gt v)

end
end Matrices
