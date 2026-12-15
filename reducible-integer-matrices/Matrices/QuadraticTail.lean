module

public import Matrices.BalancedChartRadius
public import Matrices.FlagCountFin
public import Matrices.FlagLogSmall
public import Matrices.FlagPatternUpper
public import Matrices.GapDecay
public import Matrices.LineEntryMinimum
public import Matrices.PatternLower
public import Matrices.PlaneSectionLimit
public import Matrices.QuadraticOverlap
public import Matrices.SectionCoset

@[expose] public section


namespace Matrices
open Real Matrix MeasureTheory Filter
open scoped ENNReal
noncomputable section
variable {r : ℕ}

def flagSubsetDomain (d : Fin r → ℕ) (S : Set (∀ i,Fin (d i+1) → ℝ)) :=
  flagQRChart (flagSizes d) ''
    (S ×ˢ flagUnitCube (flagSizes d) ×ˢ flagCube (flagSizes d))

theorem flagSubsetDomain_measurable (d : Fin r → ℕ) (S : Set (∀ i,Fin (d i+1) → ℝ)) (hS : MeasurableSet S) :
    MeasurableSet (flagSubsetDomain d S) := by
  let _ : ∀ a, StandardBorelSpace (UpperEntries (flagSizes d) ℝ a) := fun a =>
    inferInstanceAs (StandardBorelSpace
      (Fin (flagSizes d a.val.1) → Fin (flagSizes d a.val.2) → ℝ))
  let n := ∑ i, flagSizes d i
  let _ : MeasurableSpace.CountablySeparated (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (MeasurableSpace.CountablySeparated (Fin n → Fin n → ℝ))
  exact ((measurable_flagQRChart (flagSizes d)).measurableEmbedding (flagQRChart_injective _)).measurableSet_image'
    ((hS).prod ((measurable_flagUnitCube _).prod (flagCube_measurable _)))

theorem flagSubsetDomain_iff (d : Fin r → ℕ) (S : Set (∀ i,Fin (d i+1) → ℝ))
    (p : FlagChartParams (flagSizes d)) :
    flagQRChart (flagSizes d) p ∈ flagSubsetDomain d S ↔
      p.1 ∈ S ∧ p.2.1 ∈ flagUnitCube (flagSizes d) ∧
        p.2.2 ∈ flagCube (flagSizes d) :=
  (flagQRChart_injective _).mem_set_image

theorem flagCountFin_subset_integral (d : Fin r → ℕ) (T c : ℝ) (U : Set (∀ i,Fin (d i+1) → ℝ)) (hU : MeasurableSet U) :
    (∫⁻ A in qrUpper ⁻¹' flagSubsetDomain d U, flagCountFin (flagSizes d) (c*T) A
      ∂matrixVolume _ _) = qrSphereMass (∑ i, flagSizes d i) *
        ∫⁻ t in U, ∫⁻ u in flagUnitCube (flagSizes d), flagCoordinateSlice (flagSizes d) (c*T) t u := by
  let m := flagSizes d
  let S := flagSubsetDomain d U
  rw [flagCountFin_qr _ _ (flagSubsetDomain_measurable d U hU)]
  congr 1
  rw [← lintegral_indicator (hU)]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ U
  · rw [Set.indicator_of_mem ht, ← lintegral_indicator (measurable_flagUnitCube m),
      ← lintegral_const_mul' _ _ (show qrFlatDensity (flagLogsJoin m t) ≠ ⊤ from
        ENNReal.ofReal_ne_top)]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ flagUnitCube m
    · rw [Set.indicator_of_mem hu]
      have he (X : FlagShears m) :
          S.indicator (flagCountFin m (c*T)) (flagQRChart m (t,u,X)) =
          (flagCube m).indicator (fun Y => flagCountFin m (c*T) (flagQRChart m (t,u,Y))) X := by
        have h : flagQRChart m (t,u,X) ∈ S ↔ X ∈ flagCube m := by
          exact (flagSubsetDomain_iff d U (t,u,X)).trans
            ⟨fun h => h.2.2, fun hx => ⟨ht,hu,hx⟩⟩
        by_cases hx : X ∈ flagCube m
        · rw [Set.indicator_of_mem (h.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt h.mp hx), Set.indicator_of_notMem hx]
      rw [lintegral_congr he, lintegral_indicator (flagCube_measurable m),
        flag_density_split m _ u]
      simp_rw [flagCountFin_chart]
      unfold flagCoordinateSlice
      simp only [mul_assoc, mul_comm]
      rfl
    · have hz (X : FlagShears m) :
          S.indicator (flagCountFin m (c*T)) (flagQRChart m (t,u,X)) = 0 :=
        Set.indicator_of_notMem (fun h => hu ((flagSubsetDomain_iff d U (t,u,X)).mp h).2.1) _
      rw [Set.indicator_of_notMem hu,lintegral_congr hz,lintegral_zero,mul_zero]
  · have hz (u : FlagInternal m) (X : FlagShears m) :
        S.indicator (flagCountFin m (c*T)) (flagQRChart m (t,u,X)) = 0 :=
      Set.indicator_of_notMem (fun h => ht ((flagSubsetDomain_iff d U (t,u,X)).mp h).1) _
    rw [Set.indicator_of_notMem ht]
    rw [lintegral_congr (fun u => (lintegral_congr (hz u)).trans lintegral_zero), lintegral_zero, mul_zero]


theorem flag_subset_bound (d : Fin r → ℕ) {c B D : ℝ} (hc : 0 < c) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {T : ℝ}, 1 ≤ T → ∀ U, MeasurableSet U →
      U ⊆ flagLogRegion d T B D →
    (∫⁻ A in qrUpper ⁻¹' flagSubsetDomain d U, flagCountFin (flagSizes d) (c*T) A
      ∂matrixVolume _ _) ≤ C * ENNReal.ofReal T ^ ((∑ i, flagSizes d i)^2-crossDegree (flagSizes d)) *
        ∫⁻ t in U, flagGapWeight d T t := by
  let m := flagSizes d
  let n := ∑ i, m i
  let p := n^2-crossDegree m
  let A := ENNReal.ofReal (exp ((n : ℝ)*D))
  let P := qrSphereMass n * (A * flagNumericCoeff d c)
  have hf : A * flagNumericCoeff d c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (flagNumericCoeff_ne_top d c)
  have hp : P ≠ ⊤ := ENNReal.mul_ne_top (qrSphereMass_ne_top n) hf
  refine ⟨P,hp,?_⟩
  intro T ht U hU hs
  rw [flagCountFin_subset_integral d T c U hU]
  unfold P
  rw [mul_assoc (qrSphereMass _) _ (ENNReal.ofReal T ^ p), mul_assoc (qrSphereMass _)]
  apply mul_le_mul_right
  have hfin : A * flagNumericCoeff d c * ENNReal.ofReal T ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top hf (by finiteness)
  rw [← lintegral_const_mul' _ _ hfin]
  apply setLIntegral_mono' hU
  intro t htu
  have ht' := hs htu
  have ha : flagDetDensity (m := m) t ≤ A := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht'.1) (Nat.cast_nonneg _)))
  let Z := A * flagNumericCoeff d c * ENNReal.ofReal T ^ p * flagGapWeight d T t
  refine le_trans (b := ∫⁻ _u in flagUnitCube m, Z) ?_
    (by rw [setLIntegral_const, volume_flagUnitCube, mul_one])
  apply setLIntegral_mono' (measurable_flagUnitCube m)
  intro u hu
  refine (mul_le_mul' ha (flag_numeric_bound d t u
    (fun i => hu i (Set.mem_univ _)) ht'.2.2 hc ht)).trans_eq ?_
  unfold Z flagGapWeight
  rw [← mul_assoc, ← mul_assoc]

end
end Matrices
namespace Matrices
open Real Matrix MeasureTheory Filter
open scoped ENNReal

theorem flag_tail_integral (d : Fin 2 → ℕ) {c B D δ : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ T : ℝ in atTop,
    (∫⁻ A in qrUpper ⁻¹' flagSubsetDomain d (flagLogRegion d T B D \ flagSmallGaps d a),
      flagCountFin (flagSizes d) (c*T) A ∂matrixVolume _ _) ≤
      ENNReal.ofReal (δ * T^((∑ i,flagSizes d i)^2-crossDegree (flagSizes d)) * log T) := by
  obtain ⟨C,hC,h⟩ := flag_subset_bound (B := B) (D := D) d hc
  obtain ⟨J,hJ,hb⟩ := flag_log_bad_region_bound (r := 1) d hB hD
  let F := J * (4*B+1)
  have hF : 0 < F := by unfold F; positivity
  let η := δ / (C.toReal * F + 1)
  have hη : 0 < η := by unfold η; positivity
  let a := max 0 (-log η)
  have ha : 0 ≤ a := le_max_left ..
  have hηa : exp (-a) ≤ η := by
    conv_rhs => rw [← exp_log hη]
    exact exp_le_exp.mpr (by linarith [show -log η ≤ a from le_max_right ..])
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*a))] with T ht hl
  have ht0 : 0 < T := by linarith
  have hlog := log_nonneg ht
  have he : log T*T⁻¹ ≤ 2*η := (log_inv_le_half_exp ht0).trans
    (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (show -(log T/2) ≤ -a by linarith)).trans hηa)
      (by norm_num))
  have hv : (∫⁻ t in flagLogRegion d T B D \ flagSmallGaps d a,flagGapWeight d T t) ≤
      ENNReal.ofReal (F*η*log T) := by
    refine (hb ht ha).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_one]
    apply mul_le_mul_of_nonneg_right _ hlog
    unfold F
    rw [mul_assoc J]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left he hB]) hJ.le
  let p := (∑ i,flagSizes d i)^2-crossDegree (flagSizes d)
  refine (h ht _ ((flagLogRegion_measurable ..).diff (flagSmallGaps_measurable ..))
    Set.sdiff_subset).trans ((mul_le_mul_right hv _).trans ?_)
  rw [← ENNReal.ofReal_pow ht0.le,← ENNReal.ofReal_toReal hC,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh : C.toReal * F * η ≤ δ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
      (div_mul_cancel₀ δ (by positivity : C.toReal*F+1 ≠ 0))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (pow_nonneg ht0.le p)) hlog)
  ring

end Matrices

namespace Matrices
open Matrix Module Real MeasureTheory Polynomial Filter
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section

def binaryBalanced {n : ℕ} (l : Fin n → Fin 2) (k : ℕ) (C : ℝ) (W : RatSpace n) : Prop :=
  ∃ (γ : GL (Fin n) ℤ) (e : SectionSpace l ≃L[ℝ] SectionSpace l),
    Submodule.span ℚ ((fun j i => (γ i j : ℚ)) '' {j | l j = 0}) = W ∧
    e.toLinearMap = (flagEntryTransport l (qrUpper (integralGLMap _ γ).val)
      (qrUpper (integralGLMap _ γ).val)⁻¹).toEuclideanLin ∧
    |e.toLinearMap.det| = rationalHeight W ^ n ∧
    latticeCellRadius (entryLattice e) ≤ C * rationalHeight W ^ ((k:ℝ)⁻¹)

theorem binary_first_span {m : Fin 2 → ℕ} {γ : GL (Fin (∑ i,m i)) ℤ}
    {W : ℕ → RatSpace (∑ i,m i)} (h : HasFlagColumns m γ W) :
    Submodule.span ℚ ((fun j i => (γ i j : ℚ)) '' {j | flagLevel m j = 0}) = W 1 := by
  have he : {j | flagLevel m j = 0} = {j | (flagLevel m j).val < (1:Fin 3).val} := by
    ext j
    simp only [Set.mem_ofPred_eq,Fin.val_one,← Fin.val_inj,Fin.val_zero]
    omega
  rw [he]
  exact h 1

set_option maxHeartbeats 800000 in
theorem binary_chart_tail (d : Fin 2 → ℕ) {T B D a : ℝ} (ha : 0 ≤ a) :
    let m := flagSizes d
    let n := ∑ i,m i
    ∀ (γ : GL (Fin n) ℤ) (G : OrderedSquare m ℝ)
      (W : ℕ → RatSpace n), HasFlagColumns m γ W → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      qrUpper (G * (integralGLMap _ γ).val) ∈ flagReductionDomain d T B D →
      ¬binaryBalanced (flagLevel m) (m 1) (balancedRadiusCost n (flagEntryDimension m) a) (W 1) →
      qrUpper (G * (integralGLMap _ γ).val) ∈
        flagSubsetDomain d (flagLogRegion d T B D \ flagSmallGaps d a) := by
  intro m n γ G W had hg hgi hgi' hchart hb
  obtain ⟨p,⟨ht,hu,hx⟩,hp⟩ := hchart
  refine ⟨p,⟨⟨ht,?_⟩,hu,hx⟩,hp⟩
  intro hgap
  apply hb
  let R := qrUpper (integralGLMap _ γ).val
  let A := flagEntryTransport (flagLevel m) R R⁻¹
  have hdet : |LinearMap.det A.toEuclideanLin| = rationalHeight (W 1) ^ n := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    refine (flagEntry_chain_det m γ W had).trans ?_
    unfold chainHeight n
    rw [Fin.prod_univ_one]
    exact congrArg (fun k : ℕ => rationalHeight (W 1) ^ k) (Fin.sum_univ_two m).symm
  have hn := abs_ne_zero.mp (hdet.trans_ne (pow_pos (rationalHeight_pos _) n).ne')
  let e := (A.toEuclideanLin.equivOfDetNeZero hn).toContinuousLinearEquiv
  exact ⟨γ,e,binary_first_span had,rfl,hdet,balanced_chart_cell_radius d ha p ht hu
    (fun i j => hgap ⟨i,j⟩) γ G W had hg hgi hgi' hp.symm e rfl⟩

def BinaryDatum {n : ℕ} (m : Fin 2 → ℕ) (A : Mat n) (V : RatSpace n) : Prop :=
  ∃ f : Fin 2 → ℚ[X], (∀ i, (f i).Monic ∧ (f i).natDegree = m i) ∧
    Pairwise (fun i j => IsCoprime (f i) (f j)) ∧ A.charpoly = ∏ i, f i ∧
    V = flagKernel A.toLin' f 1

private theorem binary_encoding (d : Fin 2 → ℕ) :
    let m := flagSizes d
    let n := ∑ i, m i
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ {T : ℝ} {G : OrderedSquare m ℝ},
      2 ≤ T → IsUnit G → ‖G‖ < 2 → ‖G⁻¹‖ < 2 →
      ∀ A : OrderedSquare m ℤ, (∀ i j, |(A i j : ℝ)| ≤ T) →
        ∀ (V : RatSpace n), BinaryDatum m (A.map (Int.castRingHom ℚ)) V →
        ∀ {a : ℝ}, 0 ≤ a →
        ¬binaryBalanced (flagLevel m) (m 1) (balancedRadiusCost n (flagEntryDimension m) a) V →
        ∃ γ : GL (Fin n) ℤ,
          let H := G * (integralGLMap _ γ).val
          let M := (γ⁻¹).val * A * γ.val
          Submodule.span ℚ ((fun j i => (γ i j : ℚ)) '' {j | flagLevel m j = 0}) = V ∧
          qrUpper H ∈ flagSubsetDomain d (flagLogRegion d T B D \ flagSmallGaps d a) ∧
          frob (H * M.map Int.cast * H⁻¹) ≤ 4 * (n : ℝ)^3 * T ∧ validFlagData m M := by
  intro m n
  obtain ⟨B,D,hB,hD,hr⟩ := adapted_flag_representative d (one_le_flagHeightConstant n) (n^2)
  refine ⟨B,D,hB,hD,?_⟩
  rintro T G hT hu h hi A hA _ ⟨f,hf,hc,he,rfl⟩ a ha hb
  have ht : 1 ≤ T := by linarith
  let W := flagKernel (A.map (Int.castRingHom ℚ)).toLin' f
  have hp := flag_prefix_height (zero_le_one.trans ht) hA (fun j => (hf j).1) hc he
  have hd (j : ℕ) : finrank ℚ (W j) = ∑ i with i.val < j, m i := by
    simpa only [fun i => (hf i).2] using (hp j).1
  have hh (i : Fin 2) : rationalHeight (W i.val) ≤ flagHeightConstant n * T^(n^2) := by
    let s := ∑ j : Fin 2 with j.val < i.val, (f j).natDegree
    have hs : s ≤ n := by
      rw [show s = finrank ℚ (W i.val) from (hp i.val).1.symm]
      simpa [n] using (W i.val).finrank_le
    exact (hp i.val).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (show s * (n-s) ≤ n^2 by
        rw [sq]; exact Nat.mul_le_mul hs (Nat.sub_le _ _)))
      (zero_le_one.trans (one_le_flagHeightConstant n)))
  obtain ⟨γ,hq,hs⟩ := hr W (flagKernel_mono _ _) hd hT hh hu h hi
  refine ⟨γ,binary_first_span hs,binary_chart_tail d ha γ G W hs hu h hi hq hb,?_,flag_coprime_conjugate m A γ f hs hc⟩
  have eq := integer_representative_conjugation hu.unit γ A
  exact (congrArg frob eq).le.trans (averaging_conjugate_norm G (A.map (Int.castRingHom ℝ))
    (zero_le_one.trans ht) h hi hA)

private theorem binary_pointwise {d : Fin 2 → ℕ} (b : Body) {T L : ℝ}
    (G : OrderedSquare (flagSizes d) ℝ) (U : Set (∀ i,Fin (d i+1) → ℝ))
    (s : Finset (Mat (∑ i,flagSizes d i) × RatSpace (∑ i,flagSizes d i)))
    (hs : ∀ i ∈ s, InRegion b T i.1)
    (henc : ∀ i : s, ∀ A : OrderedSquare (flagSizes d) ℤ, A.map (Int.castRingHom ℚ) = i.val.1 →
      (∀ j k, |(A j k : ℝ)| ≤ T) →
      ∃ γ : GL (Fin (∑ i, flagSizes d i)) ℤ,
        let H := G * (integralGLMap _ γ).val
        let M := (γ⁻¹).val * A * γ.val
        Submodule.span ℚ ((fun j k => (γ k j : ℚ)) '' {j | flagLevel (flagSizes d) j = 0}) = i.val.2 ∧
        qrUpper H ∈ flagSubsetDomain d U ∧
        frob (H * M.map Int.cast * H⁻¹) ≤ L ∧ validFlagData (flagSizes d) M) :
    (s.card : ℝ≥0∞) ≤
      ∑' γ : GL (Fin (∑ i, flagSizes d i)) ℤ, (qrUpper ⁻¹' flagSubsetDomain d U).indicator
        (flagCountFin (flagSizes d) L) (G * (integralGLMap _ γ).val) := by
  classical
  let m := flagSizes d
  let n := ∑ i,m i
  have hl (i : s) : ∃ Z : OrderedSquare m ℤ, Z.map (Int.castRingHom ℚ) = i.val.1 ∧
      ∀ j k, |(Z j k : ℝ)| ≤ T := by
    choose z hz hb using (hs _ i.property).1
    exact ⟨Matrix.of z,Matrix.ext fun j k => (hz j k).symm,hb⟩
  choose A ha hb using hl
  choose γ hw hd hv using fun i : s => henc i (A i) (ha i) (hb i)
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
    qrUpper ⁻¹' flagSubsetDomain d U from hd i)]
  let F := Finset.univ.filter fun j => γ j = γ i
  let M := fun j : F => ((γ j.val)⁻¹).val * A j.val * (γ j.val).val
  have hg (j : F) : γ j.val = γ i := (Finset.mem_filter.mp j.property).2
  have hm : Function.Injective M := by
    intro j j' heq
    have hh := (hg j).trans (hg j').symm
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rw [← ha j.val,← ha j'.val]
      apply congrArg (fun Z : OrderedSquare m ℤ => Z.map (Int.castRingHom ℚ))
      apply (integralConjugation ((γ j'.val)⁻¹)).injective
      simpa [integralConjugation,M,hh] using heq
    · rw [← hw j.val,← hw j'.val,hh]
  change (F.card : ℝ≥0∞) ≤ _
  rw [← Fintype.card_coe]
  refine flagCountFin_card_le m _ M hm ?_ (fun j => (hv j.val).2)
  intro j
  rw [← hg j]
  exact (hv j.val).1

theorem binary_unbalanced (d : Fin 2 → ℕ) (b : Body) {δ : ℝ} (hδ : 0 < δ) :
    let m := flagSizes d
    let n := ∑ i,m i
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : Finset (Mat n × RatSpace n),
      (∀ i ∈ s, InRegion b T i.1 ∧ BinaryDatum m i.1 i.2 ∧
        ¬binaryBalanced (flagLevel m) (m 1) C i.2) →
      (s.card : ℝ) ≤ δ * T^(n^2-crossDegree m) * log T := by
  intro m n
  let c := 4 * (n : ℝ)^3
  have hn : 0 < n := (show 0 < m 0 from Nat.succ_pos _).trans_le
    (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hd : 0 < flagEntryDimension m := by
    have hh : Fintype.card (FlagEntry (flagLevel m)) = flagEntryDimension m :=
      flagEntry_card (flagLevel_fiber m)
    rw [← hh]
    let i : Fin n := ⟨0,hn⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨(i,i),le_rfl⟩⟩
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,D,hB,hD,henc⟩ := binary_encoding d
  obtain ⟨Ω,_,_,hp,hf,hΩ,hav⟩ := integer_incidence_average n
  let v := matrixVolume (Fin n) (Fin n) Ω
  have hv : 0 < v.toReal := ENNReal.toReal_pos hp.ne' hf
  obtain ⟨a,ha,hupper⟩ := flag_tail_integral d hc hB hD (mul_pos hδ hv)
  refine ⟨_,balancedRadiusCost_pos hn hd a,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hupper] with T hT hu
  intro s hs
  let U := flagLogRegion d T B D \ flagSmallGaps d a
  let S := qrUpper ⁻¹' flagSubsetDomain d U
  have hS : MeasurableSet S := (flagSubsetDomain_measurable d U
    ((flagLogRegion_measurable ..).diff (flagSmallGaps_measurable ..))).preimage measurable_qrUpper
  have ht : 1 ≤ T := by linarith
  have h := hav (c := (s.card : ℝ≥0∞)) hS
    (measurable_flagCountFin m (c*T)) (fun G hG =>
      binary_pointwise (d := d) b G U s (fun i hi => (hs i hi).1)
        (fun i A he hA => henc hT (hΩ G hG).1 (hΩ G hG).2.1 (hΩ G hG).2.2 A hA i.val.2
          (by rw [he]; exact (hs i.val i.property).2.1) ha (hs i.val i.property).2.2))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans hu)
  have ht' := log_nonneg ht
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  apply le_of_mul_le_mul_right _ hv
  refine hr.trans_eq ?_
  ring

end
end Matrices

namespace Matrices
open Matrix Module Real MeasureTheory Polynomial Filter Finset
noncomputable section

def BinaryTail {n : ℕ} (u : Fin n → Fin 2) (m : Fin 2 → ℕ) (b : Body) :=
  ∀ {δ : ℝ}, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : Finset (Mat n × RatSpace n),
      (∀ i ∈ s, InRegion b T i.1 ∧ BinaryDatum m i.1 i.2 ∧ ¬binaryBalanced u (m 1) C i.2) →
      (s.card : ℝ) ≤ δ * T^(n^2-crossDegree m) * log T

def BinaryLower (n : ℕ) (m : Fin 2 → ℕ) (b : Body) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ W : RatSpace n,
    finrank ℚ W = m 0 → rationalHeight W ^ n ≤ sqrt T →
    T^(n^2-crossDegree m) * (1 / rationalHeight W ^ n) ≤ K *
      ((family b T (fun A : Mat n => HasPattern m A.charpoly true ∧
        ∀ x ∈ W, A *ᵥ x ∈ W)).card : ℝ)

theorem binaryLower {n : ℕ} (m : Fin 2 → ℕ) (hm : ∀ i, 0 < m i) (hn : (∑ i,m i) = n)
    (b : Body) : BinaryLower n m b := by
  subst n
  obtain ⟨p,hp,B,hB⟩ := cyclic_labels_exist m
  let _ : Fact p.Prime := hp
  let d := flagEntryDimension m
  have hvol := flagBallVolume_pos d
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.out.pos
  refine ⟨(2:ℝ)^d * p^d / flagBallVolume d,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((2 * (p:ℝ) * cellHeightCost d)^2)] with T ht
  intro W hW hw
  let F : Fin 1 → RatSpace (∑ i,m i) := fun _ => W
  have hs : flagSteps m ⊥ F := by
    intro i
    fin_cases i
    change ⊥ ≤ W ∧ finrank ℚ W = finrank ℚ (⊥ : RatSpace (∑ i,m i)) + m 0
    simp [hW]
  have he : chainHeight m F = rationalHeight W ^ (∑ i,m i) := by
    rw [chainHeight,Fin.prod_univ_one]
    exact congrArg (fun k : ℕ => rationalHeight W ^ k) (Fin.sum_univ_two m).symm
  obtain ⟨s,h,hc⟩ := flagEntry_lower m hm b B hB F hs ht (he.trans_le hw)
  have hc' : (T/2)^d * flagBallVolume d ≤ (s.card : ℝ) * (p^d * chainHeight m F) := hc
  rw [he,div_pow] at hc'
  rw [← flagEntryDimension_eq]
  refine le_trans (b := ((2:ℝ)^d * p^d / flagBallVolume d) * s.card) ?_ ?_
  · have hh := rationalHeight_pos W
    change T^d * _ ≤ _
    field_simp at hc' ⊢
    linarith
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro A hA
    obtain ⟨ha,hb,hm⟩ := h A hA
    exact mem_family.mpr ⟨ha,hb,fun x hx => hm 0 ⟨x,hx,rfl⟩⟩

theorem binaryTail_exists {n : ℕ} (m : Fin 2 → ℕ) (hm : ∀ i, 0 < m i)
    (hn : (∑ i,m i) = n) (b : Body) :
    ∃ u : Fin n → Fin 2, Monotone u ∧ (∀ i, (univ.filter (fun j => u j = i)).card = m i) ∧
      BinaryTail u m b := by
  let d := fun i => m i - 1
  have he : m = flagSizes d := funext fun i => (Nat.sub_add_cancel (hm i)).symm
  subst n
  rw [he]
  exact ⟨_,flagLevel_mono _,flagLevel_fiber _,fun hδ => binary_unbalanced d b hδ⟩

theorem quadratic_binaryDatum {l : ℕ} {p : QuadraticPair l} {f g : ℚ[X]}
    (h : quadraticPrimary p f g) : BinaryDatum ![2,l] p.1 p.2 := by
  obtain ⟨hf,hg,_,_,hc,hd,he,h,hW⟩ := h
  refine ⟨![f,g],?_,?_,h.trans (Fin.prod_univ_two ![f,g]).symm,?_⟩
  · intro i
    fin_cases i
    · exact ⟨hf,hd⟩
    · exact ⟨hg,he⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hc
    · exact hc.symm
    · exact (hij rfl).elim
  · rw [flagKernel,prefixProduct,Finset.prod_filter,Fin.prod_univ_two]
    simpa using hW

end
end Matrices

namespace Matrices
open Matrix Module Real MeasureTheory Polynomial Filter Finset Metric
noncomputable section

variable {l : ℕ} {u : Fin (2+l) → Fin 2} {b : Body}

theorem quadratic_tail_count (hl : 2 ≤ l)
    (hu : BinaryTail u ![2,l] b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ s : Finset (RationalPlane (2+l)),
      (∀ W ∈ s, ¬binaryBalanced u l C W.val) →
      (∑ W ∈ s, (quadraticPlaneCount l b T W : ℝ)) ≤ δ * T^((2+l)^2-2*l) * log T := by
  classical
  obtain ⟨C,hC,h⟩ := hu hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T ht
  intro s hs
  let F (W : RationalPlane (2+l)) := (family b T
    (fun A : Mat (2+l) => HasPattern ![2,l] A.charpoly true ∧
      ∀ x ∈ W.val, A *ᵥ x ∈ W.val)).map (Function.Embedding.sectL (Mat (2+l)) W.val)
  have he (W : RationalPlane (2+l)) (p : QuadraticPair l) (hp : p ∈ F W) :
      p ∈ quadraticIncidences hl b T ∧ W.val = p.2 := by
    obtain ⟨A,hA,rfl⟩ := mem_map.mp hp
    obtain ⟨ha,hb,hc⟩ := mem_family.mp hA
    exact ⟨(mem_quadraticIncidences hl).mpr ⟨ha,hb,W.property,hc⟩,rfl⟩
  have hh := ht (s.biUnion F) (by
    intro p hp
    obtain ⟨W,hw,hp⟩ := mem_biUnion.mp hp
    obtain ⟨h,hW⟩ := he W p hp
    obtain ⟨f,g,hfg⟩ := quadraticPrimary_exists hl h
    exact ⟨((mem_quadraticIncidences hl).mp h).1,quadratic_binaryDatum hfg,
      hW ▸ hs W hw⟩)
  rw [crossDegree_two,card_biUnion,Nat.cast_sum] at hh
  · simpa only [F,card_map,quadraticPlaneCount] using hh
  · intro W _ V _ hw
    apply disjoint_left.mpr
    intro p hp hq
    exact hw (Subtype.ext (((he W p hp).2).trans (he V p hq).2.symm))

theorem quadratic_lower_scale (hl : 2 ≤ l) (b : Body) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ W : RationalPlane (2+l),
      rationalHeight W.val ^ (2+l) ≤ sqrt T →
      T^((2+l)^2-2*l) * (1/rationalHeight W.val^(2+l)) ≤ K * quadraticPlaneCount l b T W := by
  obtain ⟨K,hK,h⟩ := binaryLower (n := 2+l) ![2,l] (by
    intro i
    fin_cases i
    · exact Nat.succ_pos _
    · exact lt_of_lt_of_le (by decide : 0 < 2) hl) (by rw [Fin.sum_univ_two]; rfl) b
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T ht
  intro W hW
  simpa only [crossDegree_two,quadraticPlaneCount] using ht W.val W.property hW

theorem quadratic_tail_mass (hl : 2 ≤ l)
    (hu : BinaryTail u ![2,l] b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    (∀ᶠ T : ℝ in atTop, ∀ s : Finset (RationalPlane (2+l)),
      (∀ W ∈ s, ¬binaryBalanced u l C W.val) →
      (∑ W ∈ s, (quadraticPlaneCount l b T W : ℝ)) ≤ ε * T^((2+l)^2-2*l) * log T) ∧
    (∀ᶠ X : ℝ in atTop, ∀ s : Finset (RationalPlane (2+l)),
      (∀ W ∈ s, ¬binaryBalanced u l C W.val ∧ rationalHeight W.val ≤ X) →
      (∑ W ∈ s, sectionVolume u b (euclideanSpan W.val) / rationalHeight W.val^(2+l)) ≤ ε * log X) := by
  let n := 2+l
  let d := n^2 - 2*l
  let V := volume.real (closedBall (0 : SectionSpace u) ((n:ℝ)+1))
  have hv : 0 ≤ V := measureReal_nonneg
  obtain ⟨K,hK,hk⟩ := quadratic_lower_scale hl b
  let δ := ε / (V*K*((n:ℝ)*2)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : V*K*((n:ℝ)*2)*δ+δ = ε := by
    unfold δ
    rw [← add_one_mul,mul_div_cancel₀ _ (by positivity : V*K*((n:ℝ)*2)+1 ≠ 0)]
  obtain ⟨C,hC,h⟩ := quadratic_tail_count hl hu hδ
  refine ⟨C,hC,?_,?_⟩
  · filter_upwards [h,eventually_ge_atTop (1:ℝ)] with T ht hT
    intro s hs
    have hh : δ ≤ ε := by rw [← hd]; exact le_add_of_nonneg_left (by positivity)
    exact (ht s hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (pow_nonneg (zero_le_one.trans hT) _)) (log_nonneg hT))
  · have hlim : Tendsto (fun X : ℝ => (X^n)^2) atTop atTop :=
      (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp
        (tendsto_pow_atTop (show n ≠ 0 by unfold n;omega))
    filter_upwards [hlim.eventually h,hlim.eventually hk,eventually_ge_atTop (1:ℝ)] with X ht hq hX
    intro s hs
    let T := (X^n)^2
    have hX' : 0 < X := zero_lt_one.trans_le hX
    have hT : 0 < T := by unfold T; positivity
    apply le_of_mul_le_mul_left _ (pow_pos hT d)
    calc
      _ ≤ V*K * ∑ W ∈ s, (quadraticPlaneCount l b T W : ℝ) := by
        rw [mul_sum,mul_sum]
        apply sum_le_sum
        intro W hW
        have hle : rationalHeight W.val ^ n ≤ sqrt T := by
          rw [show T = (X^n)^2 from rfl,Real.sqrt_sq (by positivity)]
          exact pow_le_pow_left₀ (rationalHeight_pos _).le (hs W hW).2 _
        have hh := mul_le_mul_of_nonneg_left (hq W hle) hv
        have hm : sectionVolume u b (euclideanSpan W.val) ≤ V :=
          (le_abs_self _).trans (sectionVolume_bound ..)
        refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm
          (pow_nonneg (rationalHeight_pos _).le _)) (pow_nonneg hT.le d)).trans ?_
        rw [mul_assoc V] 
        convert hh using 1
        ring
      _ ≤ V*K * (δ * T^d * log T) :=
        mul_le_mul_of_nonneg_left (ht s (fun W hW => (hs W hW).1)) (by positivity)
      _ = T^d * (V*K*((n:ℝ)*2)*δ*log X) := by
        unfold T
        rw [log_pow,log_pow]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith : V*K*((n:ℝ)*2)*δ ≤ ε) (log_nonneg hX)) (pow_nonneg hT.le _)

end
end Matrices

namespace Matrices
open Matrix Module Submodule Finset
noncomputable section

variable {n : ℕ} (u : Fin n → Fin 2) (γ : GL (Fin n) ℤ) (W : RatSpace n)
    (hw : span ℚ ((fun j i => (γ i j : ℚ)) '' {j | u j = 0}) = W)

include hw in
theorem binary_preserving (A : Matrix (Fin n) (Fin n) ℤ) :
    (∀ x ∈ W, A.map (Int.castRingHom ℚ) *ᵥ x ∈ W) ↔
      ∀ i j,u j < u i → ((γ⁻¹).val * A * γ.val) i j = 0 := by
  constructor
  · intro hinv i j hij
    let f : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
      (LinearMap.proj i).comp ((γ⁻¹).val.map (Int.castRingHom ℚ)).toLin'
    have hf : W ≤ LinearMap.ker f := by
      rw [← hw]
      apply span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      have hne : i ≠ t := by
        intro he
        subst t
        change u i = 0 at ht
        rw [ht] at hij
        exact (not_lt.mpr (Fin.zero_le _)) hij
      change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) (fun u => γ u t)) i = 0
      rw [← castRatVec_mulVec]
      change (((γ⁻¹).val * γ.val) i t : ℚ) = 0
      simp [hne]
    have hc : castRatVec (Fin n) (fun u => γ u j) ∈ W := by
      rw [← hw]
      exact subset_span ⟨j,show u j = 0 by omega,rfl⟩
    have he := hf (hinv _ hc)
    change ((γ⁻¹).val.map (Int.castRingHom ℚ) *ᵥ
      (A.map (Int.castRingHom ℚ) *ᵥ castRatVec (Fin n) (fun u => γ u j))) i = 0 at he
    rw [← castRatVec_mulVec, ← castRatVec_mulVec] at he
    rw [Matrix.mul_assoc]
    exact_mod_cast (show (((γ⁻¹).val * (A * γ.val)) i j : ℚ) = 0 from he)
  · intro hz
    let P (i : Fin 3) := span ℚ ((fun j k => (γ k j : ℚ)) '' {j | (u j).val < i.val})
    have hh : P 1 = W := by
      have h : {j | (u j).val < (1:Fin 3).val} = {j | u j = 0} := by
        ext j
        simp only [Set.mem_ofPred_eq,Fin.val_one,← Fin.val_inj,Fin.val_zero]
        omega
      unfold P
      rw [h,hw]
    have hm := (adapted_conjugate_iff P γ u (fun _ => rfl) A).mpr hz 1
    rw [hh] at hm
    exact fun x hx => hm ⟨x,hx,rfl⟩

include hw in
theorem binary_entry_preserves (z : FlagEntry u → ℤ) :
    ∀ x ∈ W, (flagIntMatrix u γ z).map (Int.castRingHom ℚ) *ᵥ x ∈ W := by
  apply (binary_preserving u γ W hw _).mpr
  intro i j hij
  simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  simp [entryMat,hij.not_ge]

include hw in
theorem binary_all_entries {b : Body} {T : ℝ} {A : Mat n}
    (hA : InRegion b T A) (ha : ∀ x ∈ W, A *ᵥ x ∈ W) :
    ∃ z, (flagIntMatrix u γ z).map (Int.castRingHom ℚ) = A := by
  choose v hv _ using hA.1
  let Z := Matrix.of v
  have he : Z.map (Int.castRingHom ℚ) = A := Matrix.ext fun i j => (hv i j).symm
  have hh := (binary_preserving u γ W hw Z).mp (by rwa [he])
  exact ⟨conjugatedEntry u γ Z,by rw [flagIntMatrix_conjugatedEntry u γ Z hh,he]⟩

theorem inRegion_mono {b : Body} {T S : ℝ} (ht : 0 ≤ T) (hs : T ≤ S) {A : Mat n}
    (h : InRegion b T A) : InRegion b S A := by
  refine ⟨?_,fun hb => (h.2 hb).trans (pow_le_pow_left₀ ht hs _)⟩
  intro i j
  obtain ⟨z,hz,hb⟩ := h.1 i j
  exact ⟨z,hz,hb.trans hs⟩

theorem quadratic_entry_upper {l : ℕ} {u : Fin (2+l) → Fin 2} (hu : Monotone u)
    {C : ℝ} (b : Body) {T S : ℝ} (ht : 0 < T) (hs : T ≤ S)
    (W : RationalPlane (2+l)) (h : binaryBalanced u l C W.val)
    (hr : C * rationalHeight W.val ^ ((l:ℝ)⁻¹) ≤ S) :
    (quadraticPlaneCount l b T W : ℝ) ≤
      (S+C * rationalHeight W.val ^ ((l:ℝ)⁻¹))^Fintype.card (FlagEntry u) *
        (sectionVolume u b (euclideanSpan W.val) / rationalHeight W.val^(2+l)) := by
  classical
  obtain ⟨g,e,hw,he,hd,hc⟩ := h
  obtain ⟨hf,_,hh⟩ := section_coset_sandwich u hu g W.val hw e he b 0
    (q := 1) zero_lt_one (ht.trans_le hs) (by simpa using hc.trans hr)
  let f (z : FlagEntry u → ℤ) := (flagIntMatrix u g z).map (Int.castRingHom ℚ)
  have hsub : family b T (fun A : Mat (2+l) => HasPattern ![2,l] A.charpoly true ∧
      ∀ x ∈ W.val, A *ᵥ x ∈ W.val) ⊆ hf.toFinset.image f := by
    intro A hA
    obtain ⟨ha,_,hp⟩ := mem_family.mp hA
    obtain ⟨z,hz⟩ := binary_all_entries u g W.val hw ha hp
    refine mem_image.mpr ⟨z,hf.mem_toFinset.mpr ?_,hz⟩
    simpa only [sectionCosetSet,Set.mem_ofPred_eq,one_smul,zero_add,hz] using inRegion_mono ht.le hs ha
  have hh' := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans card_image_le)
  rw [← Set.ncard_eq_toFinset_card _ hf] at hh'
  simp only [Nat.cast_one,one_pow,one_mul,hd] at hh
  refine hh'.trans ?_
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (rationalHeight_pos _) _)).mpr
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (sectionVolume_nonneg ..))
  exact pow_le_pow_left₀ (add_nonneg (ht.trans_le hs).le (latticeCellRadius_nonneg _))
    (add_le_add_right hc _) _

end
end Matrices
