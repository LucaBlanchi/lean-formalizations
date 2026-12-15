module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Norm

@[expose] public section

namespace Matrices

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Finset MeasureTheory
open scoped ENNReal NNReal Classical

variable (K : Type*) [Field K] [NumberField K]

theorem exceptional_minkowski_bound :
    (minkowskiBound K ↑1).toReal ≤ Real.sqrt (discr K).natAbs * 2^(Module.finrank ℚ K) := by
  rw [minkowskiBound,volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp only [Units.val_one,map_one,Rat.cast_one,ENNReal.ofReal_one,one_mul,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.coe_toReal,
    ENNReal.toReal_ofNat,Real.coe_sqrt,coe_nnnorm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have he : ‖discr K‖ = ((discr K).natAbs:ℝ) := by
    rw [Int.norm_eq_abs,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [he]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))

omit [NumberField K] in
lemma exceptional_integer_zero (w : InfinitePlace K) (a : 𝓞 K) (ha : a ≠ 0)
    (hw : |(w.embedding (a:K)).re| < 1) : ∀ z : ℤ, (a:K) ≠ z := by
  intro z hz
  rw [hz,map_intCast,Complex.intCast_re] at hw
  have he : |z| < 1 := by exact_mod_cast hw
  have : z = 0 := by rw [abs_lt] at he;omega
  exact ha (RingOfIntegers.coe_eq_zero_iff.mp (by change (a:K) = 0;rw [hz,this,Int.cast_zero]))

/-- Shrink the real coordinate at one archimedean place. Even at a
complex place this removes only one real dimension. -/
theorem exceptional_short_noninteger (Y : ℝ≥0)
    (hv : Real.sqrt (discr K).natAbs * 2^(Module.finrank ℚ K) <
      (Y:ℝ)^(Module.finrank ℚ K - 1)) :
    ∃ a : 𝓞 K, (∀ z : ℤ, (a:K) ≠ z) ∧ ∀ w : InfinitePlace K, w (a:K) ≤ 1 + (Y:ℝ) := by
  let w₀ := Classical.choice (inferInstance : Nonempty (InfinitePlace K))
  let f (w : InfinitePlace K) : ℝ≥0 := if w = w₀ then
    (if IsReal w₀ then 1 else NNReal.sqrt Y) else Y
  have hsum : (∑ w ∈ univ.erase w₀, mult w) + mult w₀ = Module.finrank ℚ K := by
    rw [sum_erase_add _ _ (mem_univ _),sum_mult_eq]
  have hprod : (∏ w, (f w)^(mult w)) = Y^(Module.finrank ℚ K-1) := by
    rw [← prod_erase_mul _ _ (mem_univ w₀)]
    have he : (∏ w ∈ univ.erase w₀, (f w)^(mult w)) =
        Y^(∑ w ∈ univ.erase w₀, mult w) := by
      rw [← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun w hw => by simp [f,(mem_erase.mp hw).1]
    rw [he]
    by_cases hw : IsReal w₀
    · simp [f,hw,mult] at hsum ⊢
      rw [← hsum,Nat.add_sub_cancel]
    simp [f,hw,mult] at hsum ⊢
    rw [← pow_succ]
    congr 1
    omega
  have ht : minkowskiBound K ↑1 < (↑(∏ w, (f w)^(mult w)):ℝ≥0∞) := by
    rw [hprod,← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K _).ne ENNReal.coe_ne_top,
      ENNReal.coe_toReal,NNReal.coe_pow]
    exact (exceptional_minkowski_bound K).trans_lt hv
  by_cases hw : IsReal w₀
  · have hb : minkowskiBound K ↑1 < volume (convexBodyLT K f) := by
      rw [convexBodyLT_volume]
      exact ht.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K))
    obtain ⟨a,ha,hw'⟩ := exists_ne_zero_mem_ringOfIntegers_lt K hb
    have hu : w₀ (a:K) < 1 := by simpa [f,hw] using hw' w₀
    refine ⟨a,exceptional_integer_zero K w₀ a ha ?_,fun w => ?_⟩
    · exact (Complex.abs_re_le_norm _).trans_lt (by rwa [norm_embedding_eq])
    by_cases h : w = w₀
    · rw [h]
      exact hu.le.trans (le_add_of_nonneg_right (by positivity))
    exact (show w (a:K) < Y by simpa [f,h] using hw' w).le.trans
      (le_add_of_nonneg_left zero_le_one)
  let w : {w : InfinitePlace K // IsComplex w} := ⟨w₀,not_isReal_iff_isComplex.mp hw⟩
  have hb : minkowskiBound K ↑1 < volume (convexBodyLT' K f w) := by
    rw [convexBodyLT'_volume]
    exact ht.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor K))
  obtain ⟨a,ha,hw',hr,hi⟩ := exists_ne_zero_mem_ringOfIntegers_lt' K w hb
  refine ⟨a,exceptional_integer_zero K w₀ a ha hr,fun u => ?_⟩
  by_cases hu : u = w₀
  · rw [hu,← norm_embedding_eq]
    have hi' : |(w₀.embedding (a:K)).im| < (Y:ℝ) := by
      simpa [w,f,hw,← NNReal.coe_pow] using hi
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hr.le hi'.le)
  exact (show u (a:K) < Y by simpa [f,hu] using hw' u hu).le.trans
    (le_add_of_nonneg_left zero_le_one)

end Matrices

namespace Matrices
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Metric Finset
open scoped ENNReal Classical

theorem exceptional_packing {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {R r : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (x : I → E) (hb : ∀ i, ‖x i‖ ≤ R)
    (hs : ∀ i j, i ≠ j → r ≤ ‖x i - x j‖) :
    (Fintype.card I:ℝ) ≤ (1+2*R/r)^Module.finrank ℝ E := by
  let B (i : I) := ball (x i) (r/2)
  have hd : Set.PairwiseDisjoint (↑(univ : Finset I)) B := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h := dist_triangle_right (x i) (x j) z
    rw [dist_eq_norm] at h
    linarith [hs i j hij,mem_ball.mp hz,mem_ball.mp hz',dist_comm z (x i),dist_comm z (x j)]
  have he : (⋃ i ∈ (univ : Finset I), B i) ⊆ ball (0:E) (R+r/2) := by
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    have hu := mem_ball.mp (Set.mem_iUnion.mp hi).choose_spec
    rw [mem_ball]
    have h := dist_triangle z (x i) 0
    rw [dist_zero_right (x i)] at h
    linarith [hb i]
  have hμ := measureReal_mono (μ := μ) he (measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hμ
  have hh (u : E) (s : ℝ) (hp : 0 < s) :
      μ.real (ball u s) = s^Module.finrank ℝ E * μ.real (ball (0:E) 1) := by
    rw [measureReal_def,Measure.addHaar_ball_of_pos μ u hp,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hp : 0 < μ.real (ball (0:E) 1) := ENNReal.toReal_pos
    (measure_ball_pos μ _ (by norm_num)).ne' measure_ball_lt_top.ne
  simp only [B,hh _ _ (by positivity : 0 < r/2),sum_const,card_univ,nsmul_eq_mul] at hμ
  rw [hh _ (R+r/2) (by positivity),← mul_assoc,mul_le_mul_iff_left₀ hp] at hμ
  rw [show 1+2*R/r = (R+r/2)/(r/2) by field_simp;ring,div_pow,le_div_iff₀ (by positivity)]
  exact hμ

end Matrices

namespace Matrices
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem exceptional_house_iff {a : K} {R : ℝ} :
    house a ≤ R ↔ ∀ φ : K →+* ℂ, ‖φ a‖ ≤ R := by
  exact pi_norm_le_iff_of_nonempty (f := canonicalEmbedding K a)

theorem exceptional_house_mixed (a : K) :
    house a = ‖mixedEmbedding K a‖ := by
  rw [norm_eq_sup'_normAtPlace]
  refine le_antisymm (exceptional_house_iff.mpr fun φ => ?_) (sup'_le _ _ fun w _ => ?_)
  · exact (show ‖φ a‖ ≤ normAtPlace (InfinitePlace.mk φ) (mixedEmbedding K a)
      by rw [normAtPlace_apply];exact le_rfl).trans (le_sup' (fun w => normAtPlace w (mixedEmbedding K a)) (mem_univ (InfinitePlace.mk φ)))
  rw [normAtPlace_apply,← norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem exceptional_house_pack {I : Type*} [Fintype I] {R r : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (x : I → K) (hb : ∀ i, house (x i) ≤ R)
    (hs : ∀ i j, i ≠ j → r ≤ house (x i-x j)) :
    (Fintype.card I:ℝ) ≤ (1+2*R/r)^Module.finrank ℚ K := by
  rw [← mixedEmbedding.finrank K]
  refine exceptional_packing MeasureTheory.volume hr hR (fun i => mixedEmbedding K (x i)) ?_ ?_
  · intro i
    rw [← exceptional_house_mixed]
    exact hb i
  intro i j hij
  rw [← map_sub,← exceptional_house_mixed]
  exact hs i j hij

theorem exceptional_integer_pack {I : Type*} [Fintype I] {R : ℝ}
    (hR : 0 ≤ R) (x : I → K) (hb : ∀ i, house (x i) ≤ R)
    (hi : ∀ i, IsIntegral ℤ (x i)) (hx : Function.Injective x) :
    (Fintype.card I:ℝ) ≤ (1+2*R)^Module.finrank ℚ K := by
  simpa only [div_one] using exceptional_house_pack zero_lt_one hR x hb
    (fun i j hij => one_le_house_of_isIntegral ((hi i).sub (hi j)) (sub_ne_zero.mpr (hx.ne hij)))

theorem exceptional_house_trace (a : 𝓞 K) :
    |(Algebra.trace ℤ (𝓞 K) a:ℝ)| ≤ Module.finrank ℚ K * house (a:K) := by
  let z := Algebra.trace ℤ (𝓞 K) a
  have he : (z:ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ (a:K) := by
    rw [← trace_eq_sum_embeddings ℂ,← Algebra.coe_trace_int]
    simp [z]
  rw [← Complex.norm_intCast,he]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun σ _ => norm_embedding_le_house (a:K) σ.toRingHom)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,AlgHom.card]

theorem exceptional_house_finite (R : ℝ) :
    {a : K | IsIntegral ℤ a ∧ house a ≤ R}.Finite := by
  apply Set.Finite.of_finite_image (f := canonicalEmbedding K) _ (canonicalEmbedding_injective K).injOn
  refine (canonicalEmbedding.integerLattice.inter_ball_finite K R).subset ?_
  rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
  exact ⟨⟨a,⟨⟨a,ha⟩,rfl⟩,rfl⟩, by rw [Metric.mem_closedBall,dist_zero_right];exact hb⟩

end Matrices

namespace Matrices
open NumberField Module

variable {K : Type*} [Field K] [NumberField K]

structure ExceptionalShortest (x : K) : Prop where
  integral : IsIntegral ℤ x
  nonzero : x ≠ 0
  centered : Algebra.trace ℚ K x = 0
  minimum : ∀ a : K, IsIntegral ℤ a → a ≠ 0 → Algebra.trace ℚ K a = 0 → house x ≤ house a

theorem exceptional_center_trace {a : K} (ha : IsIntegral ℤ a) (hn : ∀ z : ℤ, a ≠ z) :
    ∃ b : K, IsIntegral ℤ b ∧ b ≠ 0 ∧ Algebra.trace ℚ K b = 0 ∧
      house b ≤ 2*finrank ℚ K * house a := by
  let n := finrank ℚ K
  let a' : 𝓞 K := ⟨a,ha⟩
  let t := Algebra.trace ℤ (𝓞 K) a'
  let b := (n:K)*a - (t:K)
  have he : (t:ℚ) = Algebra.trace ℚ K a := Algebra.coe_trace_int a'
  have hn' : 0 < n := finrank_pos
  refine ⟨b,((isIntegral_natCast _).mul ha).sub (isIntegral_intCast _),?_,?_,?_⟩
  · intro hb
    have hh : a = algebraMap ℚ K ((t:ℚ)/n) := by
      rw [map_div₀,map_intCast,map_natCast,eq_div_iff (Nat.cast_ne_zero.mpr hn'.ne'),mul_comm]
      exact sub_eq_zero.mp hb
    rw [hh] at ha
    obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp ha)
    exact hn z (by rw [hh,← hz];simp)
  · have hh : b = n • a - algebraMap ℚ K (t:ℚ) := by simp [b,nsmul_eq_mul]
    rw [hh]
    rw [map_sub,map_nsmul,Algebra.trace_algebraMap,he,sub_self]
  · have hh : |(t:ℝ)| ≤ n * house a := exceptional_house_trace a'
    apply exceptional_house_iff.mpr
    intro φ
    unfold b
    rw [map_sub,map_mul,map_natCast,map_intCast]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast,Complex.norm_intCast]
    change _ ≤ 2*(n:ℝ)*house a
    linarith [mul_le_mul_of_nonneg_left (norm_embedding_le_house a φ) (Nat.cast_nonneg (α := ℝ) n)]

theorem exceptional_shortest {a : K} (ha : IsIntegral ℤ a) (hn : ∀ z : ℤ, a ≠ z) :
    ∃ x : K, ExceptionalShortest x ∧ house x ≤ 2*finrank ℚ K * house a := by
  obtain ⟨b,hb,hb',ht,hs⟩ := exceptional_center_trace ha hn
  let S := {y : K | IsIntegral ℤ y ∧ house y ≤ house b ∧ y ≠ 0 ∧ Algebra.trace ℚ K y = 0}
  have hf : S.Finite := (exceptional_house_finite (K := K) (house b)).subset
    (fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨x,⟨hx,hx',hx'',hxt⟩,hmin⟩ := Set.exists_min_image S house hf
    ⟨b,hb,le_rfl,hb',ht⟩
  refine ⟨x,⟨hx,hx'',hxt,?_⟩,hx'.trans hs⟩
  intro y hy hn ht
  rcases le_total (house y) (house b) with h|h
  · exact hmin y ⟨hy,h,hn,ht⟩
  exact hx'.trans h

end Matrices

namespace Matrices
open NumberField Module Real
open scoped NNReal

noncomputable def exceptionalCutoff (n : ℕ) := ((2:ℝ)^n * (8*n)^(n-1))⁻¹

lemma exceptionalCutoff_pos {n : ℕ} (hn : 2 ≤ n) : 0 < exceptionalCutoff n := by
  have hh : 0 < n := by omega
  unfold exceptionalCutoff
  positivity

theorem exceptional_minimum {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) (hd : finrank ℚ K = n) {x : K} (h : ExceptionalShortest x) :
    exceptionalCutoff n * (house x)^(n-1) ≤ √(discr K).natAbs := by
  have hx := one_le_house_of_isIntegral h.integral h.nonzero
  have hD : 1 ≤ √(discr K).natAbs := one_le_sqrt.mpr (by
    exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K))
  have hn' : 0 < n := by omega
  have hn0 : 0 < (n:ℝ) := by positivity
  unfold exceptionalCutoff
  rw [inv_mul_le_iff₀ (by positivity)]
  rcases le_or_gt (house x) (8*(n:ℝ)) with hl|hl
  · have hh := pow_le_pow_left₀ (house_nonneg x) hl (n-1)
    refine hh.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hD))
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  by_contra! hsmall
  let Y : ℝ≥0 := ⟨house x / (8*n), by positivity⟩
  have hv : √(discr K).natAbs * 2^finrank ℚ K < (Y:ℝ)^(finrank ℚ K-1) := by
    rw [hd]
    change _ < (house x / (8*n))^(n-1)
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact lt_of_eq_of_lt (by ring) hsmall
  obtain ⟨a,ha,hw⟩ := exceptional_short_noninteger K Y hv
  obtain ⟨b,hb,hb',ht,hs⟩ := exceptional_center_trace a.property ha
  have hu : house (a:K) ≤ 1 + (Y:ℝ) :=
    exceptional_house_iff.mpr (fun φ => hw (InfinitePlace.mk φ))
  have hl' : 1 < (Y:ℝ) := (one_lt_div (by positivity : 0 < 8*(n:ℝ))).mpr hl
  have hy : (Y:ℝ)*(8*n) = house x := div_mul_cancel₀ _ (by positivity)
  have he := (h.minimum b hb hb' ht).trans hs
  rw [hd] at he
  have hh : house (a:K) < 4 * (Y:ℝ) := by linarith only [hu,hl']
  exact (not_lt_of_ge he) (hy ▸ (show 2*(n:ℝ)*house (a:K) < (Y:ℝ)*(8*n) by
    calc
      _ < 2*(n:ℝ)*(4*(Y:ℝ)) := mul_lt_mul_of_pos_left hh (by positivity)
      _ = _ := by ring))

end Matrices
