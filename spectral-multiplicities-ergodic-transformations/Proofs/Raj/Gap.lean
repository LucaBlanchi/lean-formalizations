module
public import Proofs.Raj.Sym

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma letter_ip (ρ : Measure Torus) [IsProbabilityMeasure ρ] (i j : ℤ) :
    ⟪vec ρ (letter i),vec ρ (letter j)⟫ = (coeff ρ (j-i)).re := by
  have e : (∫ x, (fourier (j-i) x).re ∂ρ) = (coeff ρ (j-i)).re := integral_re (intF ρ _)
  rw [vec,vec,L2.inner_def,← e]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) ρ (letter i).poly,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) ρ (letter j).poly] with x hx hy
  rw [hx,hy,sub_eq_add_neg,fourier_add,fourier_neg]
  simp [poly,mul_comm]

lemma square_one (hd : Fades ρ) (n : ℤ) (hn : n ≠ 0) :
    ¬∀ᵐ x ∂ρ, fourier n x = 1 := by
  intro h
  have H := hd.comp (show Injective (fun i : ℤ => i*n) from
    fun _ _ he => mul_right_cancel₀ hn he).tendsto_cofinite
  have E (i : ℤ) : coeff ρ (i*n) = 1 := by
    have hh : ∀ᵐ x ∂ρ, fourier (i*n) x = 1 := by
      filter_upwards [h] with x hx
      have hh : toCircle (n • x) = 1 := Circle.coe_injective (by simpa using hx)
      rw [fourier_apply,mul_smul,toCircle_zsmul,hh];simp
    rw [coeff,integral_congr_ae hh];simp
  simp [Function.comp_def,E] at H


lemma gap_at (hd : Fades ρ) (n : ℤ) (hn : n ≠ 0) :
    |(coeff ρ n).re| < 1 := by
  have N (i : ℤ) : ‖vec ρ (letter i)‖ = 1 := by
    have h := letter_ip ρ i i
    rw [real_inner_self_eq_norm_sq,sub_self] at h
    simp [coeff] at h
    rcases h with h|h <;> nlinarith [norm_nonneg (vec ρ (letter i))]
  have e := letter_ip ρ 0 n
  rw [sub_zero] at e
  have bad (a : Word) (ha : ‖vec ρ a‖ = 0)
      (hp : ∀ x, a.poly x = 0 → fourier n x * fourier n x = 1) : False := by
    apply square_one hd (n+n) (by omega)
    rw [norm_eq_zero] at ha
    have h := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) ρ a.poly
    change vec ρ a =ᵐ[ρ] _ at h
    rw [ha] at h
    filter_upwards [h,Lp.coeFn_zero ℂ 2 ρ] with x hx h'
    rw [fourier_add]
    exact hp x (hx.symm.trans h')
  rw [abs_lt]
  constructor
  · by_contra! h
    apply bad (prod (letter 0) (letter n))
    · simp only [vec,poly,map_add]
      change ‖vec ρ (letter 0) + vec ρ (letter n)‖ = 0
      have t := norm_add_sq_real (vec ρ (letter 0)) (vec ρ (letter n))
      rw [N,N,e] at t
      nlinarith
    · intro x hx
      simp only [poly,ContinuousMap.add_apply,fourier_zero] at hx
      rw [show fourier n x = -1 from by linear_combination hx];simp
  · by_contra! h
    apply bad (prod (Word.star (letter 0)) (letter n))
    · simp only [vec,poly,map_add,map_neg]
      change ‖-vec ρ (letter 0) + vec ρ (letter n)‖ = 0
      have t := norm_add_sq_real (-vec ρ (letter 0)) (vec ρ (letter n))
      rw [norm_neg,N,N,inner_neg_left,e] at t
      nlinarith
    · intro x hx
      simp only [poly,ContinuousMap.add_apply,ContinuousMap.neg_apply,fourier_zero] at hx
      rw [show fourier n x = 1 from by linear_combination hx];simp

lemma gap (hd : Fades ρ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ n : ℤ, n ≠ 0 → |(coeff ρ n).re| ≤ 1 - c := by
  let s := {n : ℤ | ¬ ‖coeff ρ n‖ < 1/2}
  have hs : s.Finite := hd.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  have small (t : Finset ℤ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧
      ∀ n ∈ t, n ≠ 0 → |(coeff ρ n).re| ≤ 1 - c := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1/2, by norm_num,le_rfl,by simp⟩
    | @insert n t _ ih =>
      obtain ⟨c,hc,hc',h⟩ := ih
      by_cases hn : n = 0
      · exact ⟨c,hc,hc',by simp [hn]; exact h⟩
      refine ⟨min c (1-|(coeff ρ n).re|),lt_min hc (sub_pos.mpr (gap_at hd n hn)),
        (min_le_left _ _).trans hc',fun i hi hne => ?_⟩
      rcases mem_insert.mp hi with rfl|hi
      · linarith [min_le_right c (1-|(coeff ρ i).re|)]
      · linarith [min_le_left c (1-|(coeff ρ n).re|),h i hi hne]
  obtain ⟨c,hc,hc',h⟩ := small hs.toFinset
  refine ⟨c,hc,by linarith,fun i hi => ?_⟩
  by_cases hh : ‖coeff ρ i‖ < 1/2
  · linarith [Complex.abs_re_le_norm (coeff ρ i)]
  exact h i (hs.mem_toFinset.mpr hh) hi

end SpectralMultiplicity.Raj
