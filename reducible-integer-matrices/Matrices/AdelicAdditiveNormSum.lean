module

public import Matrices.AdelicAdditiveModulus
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem additiveNorm_gt (v : HeightOneSpectrum (𝓞 K)) : 1 < v.asIdeal.absNorm := by
  have h : v.asIdeal.absNorm ≠ 0 := (Ideal.absNorm_ne_zero_iff _).mpr inferInstance
  have h' : v.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  omega

set_option maxHeartbeats 600000 in
theorem additiveNorm_fiber (s : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ)
    (h : ∀ v ∈ s, v.asIdeal.absNorm = q) : s.card ≤ Module.finrank ℤ (𝓞 K) := by
  rcases s.eq_empty_or_nonempty with hs|⟨v,hv⟩
  · simp [hs]
  have hq : 1 < q := h v hv ▸ additiveNorm_gt v
  have hd : Ideal.span {(q : 𝓞 K)} ≤ ∏ w ∈ s, w.asIdeal := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ hij =>
      HeightOneSpectrum.isCoprime_of_ne i j hij)]
    exact le_iInf₂ fun w hw => h w hw ▸ Ideal.span_singleton_absNorm_le w.asIdeal
  have hm := Ideal.absNorm_dvd_absNorm_of_le hd
  rw [map_prod,Ideal.absNorm_span_natCast,Finset.prod_congr rfl h,Finset.prod_const] at hm
  exact (Nat.pow_le_pow_iff_right hq).mp (Nat.le_of_dvd (by positivity) hm)

theorem additiveNorm_summable (K : Type*) [Field K] [NumberField K] :
    Summable (fun v : HeightOneSpectrum (𝓞 K) => 1 / (v.asIdeal.absNorm : ℝ)^2) := by
  let f (v : HeightOneSpectrum (𝓞 K)) := v.asIdeal.absNorm
  let b (q : ℕ) := 1 / (q : ℝ)^2
  have hb : Summable b := Real.summable_one_div_nat_pow.mpr (by decide)
  refine summable_of_sum_le (fun _ => by positivity) (c := (Module.finrank ℤ (𝓞 K) : ℝ) *
    ∑' q, b q) ?_
  intro s
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem f hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb.sum_le_tsum (s.image f)
    (fun q _ => by unfold b; positivity)) (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  let t := s.filter (fun v => f v = q)
  have he (v) (hv : v ∈ t) : v.asIdeal.absNorm = q := (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr (s₂:=t) rfl (g:=fun _ => b q) (fun i hi => by rw [he i hi]),
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast additiveNorm_fiber t q he) (by unfold b; positivity)

end
end Matrices
