module

public import Matrices.PlaneInvariantProbability
public import Matrices.FlagEntryHeight
public import Matrices.BinaryRiemann
public import Matrices.IntegralSectionVolume
public import Matrices.LineVectors
public import Matrices.LineVolume
public import Matrices.PlaneSectionLimit
public import Matrices.RotationSectionFull

@[expose] public section

namespace Matrices
open Submodule Filter NormedSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normalize_distance {x y : E} (hy : y ≠ 0) :
    ‖x‖ * ‖normalize x - normalize y‖ ≤ 2 * ‖x-y‖ := by
  rw [← Real.norm_of_nonneg (norm_nonneg x),← norm_smul,smul_sub,norm_smul_normalize]
  have h := dist_triangle x y (‖x‖ • normalize y)
  simp only [dist_eq_norm] at h
  have he : y - ‖x‖ • normalize y = (‖y‖ - ‖x‖) • normalize y := by
    rw [sub_smul,norm_smul_normalize]
  rw [he,norm_smul,Real.norm_eq_abs,norm_normalize hy,mul_one] at h
  linarith [abs_norm_sub_norm_le y x,norm_sub_rev x y]

private theorem reflection_distance {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x : E) :
    ‖(ℝ ∙ u)ᗮ.reflection x - (ℝ ∙ v)ᗮ.reflection x‖ ≤ 4 * ‖u-v‖ * ‖x‖ := by
  have hh : ‖(inner ℝ u x) • u - (inner ℝ v x) • v‖ ≤ 2 * ‖u-v‖ * ‖x‖ := by
    rw [show (inner ℝ u x) • u - (inner ℝ v x) • v =
        (inner ℝ (u-v) x) • u + (inner ℝ v x) • (u-v) by rw [inner_sub_left]; module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,hu,mul_one]
    have h := norm_inner_le_norm (𝕜 := ℝ) v x
    rw [hv,one_mul] at h
    nlinarith [norm_inner_le_norm (𝕜 := ℝ) (u-v) x,norm_nonneg (u-v)]
  simp only [reflection_orthogonal_apply,reflection_singleton_apply,hu,hv,RCLike.ofReal_one,one_pow,div_one,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  rw [show -((2:ℝ) • (inner ℝ u x • u) - x) - -((2:ℝ) • (inner ℝ v x • v) - x) =
    (-2:ℝ) • (inner ℝ u x • u - inner ℝ v x • v) by module,norm_smul]
  norm_num
  linarith

theorem localRotation_distance {u v : E} (hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) (x : E) :
    ‖localRotation u v x - x‖ ≤ 4 * ‖u-v‖ * ‖x‖ := by
  by_cases h : u+v = 0
  · have he : v = -u := by rw [eq_neg_iff_add_eq_zero,add_comm,h]
    rw [he,sub_neg_eq_add,← two_smul ℝ u,norm_smul,hu]
    norm_num
    have hh := norm_sub_le (localRotation u (-u) x) x
    rw [LinearIsometryEquiv.norm_map] at hh
    linarith [norm_nonneg x]
  have ho : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hv' : (2:ℝ) • u ≠ 0 := smul_ne_zero (by norm_num) ho
  have hu' := normalize_distance (x := (2:ℝ) • u) h
  rw [norm_smul,hu,normalize_smul_of_pos (by norm_num : (0:ℝ)<2),
    normalize_eq_self_of_norm_eq_one hu,show (2:ℝ) • u - (u+v) = u-v by module] at hu'
  norm_num at hu'
  let y := (ℝ ∙ u)ᗮ.reflection x
  have hh := reflection_distance (norm_normalize h) hu y
  have hcong (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (he : P = Q) : P.reflection = Q.reflection := by subst Q; rfl
  rw [hcong _ (ℝ ∙ (-u-v))ᗮ (congrArg Submodule.orthogonal (show (ℝ ∙ normalize (u+v)) = ℝ ∙ (-u-v) by
    rw [NormedSpace.normalize,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr h))),
      show -u-v = (-1:ℝ) • (u+v) by module,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num : (-1:ℝ) ≠ 0))])),
    norm_sub_rev _ u,show ‖y‖ = ‖x‖ from LinearIsometryEquiv.norm_map _ x,
    show (ℝ ∙ u)ᗮ.reflection y = x from reflection_reflection _ x] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))

end
end Matrices

namespace Matrices
open Matrix Submodule Metric MeasureTheory Real
open scoped Pointwise
noncomputable section

variable {n : ℕ}

theorem pow_increment (d : ℕ) {x y M : ℝ} (hy : 0 ≤ y) (hx : y ≤ x)
    (hm : x ≤ M) (ho : 1 ≤ M) : x^d - y^d ≤ d * M^d * (x-y) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := mul_le_mul_of_nonneg_right ih (hy.trans hx)
    have h' := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ d * M^d * (x-y) by have := sub_nonneg.mpr hx; positivity)
    have h'' := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hy (hx.trans hm) d).trans
      (pow_le_pow_right₀ ho (Nat.le_succ d))) (sub_nonneg.mpr hx)
    rw [pow_succ] at h''
    rw [Nat.cast_succ,pow_succ,pow_succ,pow_succ]
    linarith

private theorem angular_entries (e : Rotation n) (i j : Fin n) : |rotationMatrix e i j| ≤ 1 := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  rw [rotationMatrix_apply]
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (e (d j)) i).trans
    ((e.norm_map (d j)).trans (d.orthonormal.1 j)).le

private theorem angular_change (l : Fin n → Fin 2) (e : Rotation n) {u v : RealVector n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (z : SectionSpace l) (i j : Fin n) :
    |sectionMatrix l (rotationMatrix (e.trans (localRotation u v))) z i j -
      sectionMatrix l (rotationMatrix e) z i j| ≤ (n:ℝ)^2 * (8 * ‖u-v‖ * ‖z‖) := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let f := e.trans (localRotation u v)
  let A := entryMat l (fun a => z a)
  have he (a b : Fin n) : |rotationMatrix f a b - rotationMatrix e a b| ≤ 4 * ‖u-v‖ := by
    have hh := localRotation_distance hu hv (e (d b))
    rw [e.norm_map,d.orthonormal.1,mul_one] at hh
    rw [rotationMatrix_apply,rotationMatrix_apply]
    have h' := PiLp.norm_apply_le (f (d b) - e (d b)) a
    rw [Real.norm_eq_abs] at h'
    exact h'.trans hh
  have ha (a b : Fin n) : |A a b| ≤ ‖z‖ := (frob_entry A a b).trans_eq (entryMat_norm l (fun a => z a))
  change |(rotationMatrix f * A * (rotationMatrix f)ᵀ) i j -
    (rotationMatrix e * A * (rotationMatrix e)ᵀ) i j| ≤ _
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,← Finset.sum_sub_distrib]
  have hall (a b : Fin n) :
      |rotationMatrix f i b * A b a * rotationMatrix f j a -
        rotationMatrix e i b * A b a * rotationMatrix e j a| ≤ 8 * ‖u-v‖ * ‖z‖ := by
    rw [show rotationMatrix f i b * A b a * rotationMatrix f j a -
        rotationMatrix e i b * A b a * rotationMatrix e j a =
        (rotationMatrix f i b - rotationMatrix e i b) * A b a * rotationMatrix f j a +
        rotationMatrix e i b * A b a * (rotationMatrix f j a - rotationMatrix e j a) by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    have h₁ := mul_le_mul (mul_le_mul (he i b) (ha b a) (abs_nonneg _) (by positivity))
      (angular_entries f j a) (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (mul_le_mul (angular_entries e i b) (ha b a) (abs_nonneg _) zero_le_one)
      (he j a) (abs_nonneg _) (by positivity)
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => hall a b)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

def angularFactor (n : ℕ) := (n:ℝ)^2 * 8 * (n+1)

theorem angular_section_le {l : Fin n → Fin 2} {i : Fin n} (hl : {k | l k = 0} = {i})
    (b : Body) {u v : RealVector n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    sectionVolume l b (ℝ ∙ u) ≤
      (1 + angularFactor n * ‖u-v‖) ^ Fintype.card (FlagEntry l) * sectionVolume l b (ℝ ∙ v) := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let e := localRotation (d i) u
  let f := e.trans (localRotation u v)
  have he : e (d i) = u := localRotation_apply ((d.orthonormal.1 i).trans hu.symm)
  have hf : f (d i) = v := by
    rw [show f (d i) = localRotation u v (e (d i)) from rfl,he,localRotation_apply (hu.trans hv.symm)]
  have hs (g : Rotation n) : sectionSpan l (rotationMatrix g) = ℝ ∙ g (d i) := by
    rw [sectionSpan_rotation,hl,Set.image_singleton]
  let T := 1 + angularFactor n * ‖u-v‖
  have ht : 1 ≤ T := by unfold T angularFactor; exact le_add_of_nonneg_right (by positivity)
  have hsub : orthogonalSection l (rotationMatrix e) b 1 ⊆ orthogonalSection l (rotationMatrix f) b T := by
    intro z hz
    cases b with
    | ball =>
      rw [orthogonalSection_ball l (rotationMatrix_orthogonal e)] at hz
      rw [orthogonalSection_ball l (rotationMatrix_orthogonal f)]
      exact closedBall_subset_closedBall ht hz
    | box =>
      have hn := orthogonalSection_subset_ball l (rotationMatrix_orthogonal e) .box zero_le_one hz
      rw [mem_closedBall,dist_zero_right,mul_one] at hn
      intro a b
      have hh := angular_change l e hu hv z a b
      have hd : |sectionMatrix l (rotationMatrix f) z a b| -
          |sectionMatrix l (rotationMatrix e) z a b| ≤ _ := (abs_sub_abs_le_abs_sub _ _).trans hh
      have ha : |sectionMatrix l (rotationMatrix e) z a b| ≤ 1 := hz a b
      unfold T angularFactor
      linarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ (n:ℝ)^2 * 8 * ‖u-v‖ by positivity)]
  have hm := measureReal_mono (μ := volume) hsub
    (isBounded_closedBall.subset (orthogonalSection_subset_ball l (rotationMatrix_orthogonal f)
      b (zero_le_one.trans ht))).measure_lt_top.ne
  rw [← orthogonalSection_smul l (rotationMatrix_orthogonal f) b (zero_lt_one.trans_le ht),
    measureReal_def,measureReal_def,Measure.addHaar_smul_of_nonneg _ (zero_le_one.trans ht),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans ht) _),
    finrank_euclideanSpace] at hm
  rw [← show sectionSpan l (rotationMatrix e) = ℝ ∙ u from (hs e).trans (by rw [he]),← show sectionSpan l (rotationMatrix f) = ℝ ∙ v from (hs f).trans (by rw [hf]),sectionVolume_eq _ _ (rotationMatrix_orthogonal e),
    sectionVolume_eq _ _ (rotationMatrix_orthogonal f)]
  exact hm

end
end Matrices

namespace Matrices
open Matrix Submodule Metric MeasureTheory Real NormedSpace
noncomputable section

variable {n : ℕ}

theorem angular_lipschitz {l : Fin n → Fin 2} {i : Fin n} (hl : {k | l k = 0} = {i})
    (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : RealVector n, ‖u‖ = 1 → ‖v‖ = 1 →
      |sectionVolume l b (ℝ ∙ u) - sectionVolume l b (ℝ ∙ v)| ≤ C * ‖u-v‖ := by
  let d := Fintype.card (FlagEntry l)
  let A := angularFactor n
  let M := 1 + A * 2
  let V := volume.real (closedBall (0 : SectionSpace l) (n+1:ℝ))
  have ha : 0 ≤ A := by unfold A angularFactor; positivity
  have hm : 1 ≤ M := by unfold M; linarith
  have hp : 0 ≤ V := measureReal_nonneg
  let C := (d:ℝ)*M^d*A*V
  have hh (u v : RealVector n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      sectionVolume l b (ℝ ∙ u) - sectionVolume l b (ℝ ∙ v) ≤ C * ‖u-v‖ := by
    have he := angular_section_le hl b hu hv
    have h₁ : 1 ≤ 1+A*‖u-v‖ := le_add_of_nonneg_right (by positivity)
    have h₂ : 1+A*‖u-v‖ ≤ M := by
      have hh := norm_sub_le u v
      rw [hu,hv,one_add_one_eq_two] at hh
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hh ha)
    have h₃ := pow_increment d zero_le_one h₁ h₂ hm
    rw [one_pow,add_sub_cancel_left] at h₃
    have h₄ : sectionVolume l b (ℝ ∙ v) ≤ V := (le_abs_self _).trans (sectionVolume_bound _ _ _)
    have h₅ := mul_le_mul h₃ h₄ (sectionVolume_nonneg _ _ _) (by positivity)
    unfold C A d at *
    linarith
  refine ⟨C,by unfold C; positivity,fun u v hu hv => abs_sub_le_iff.mpr ⟨hh u v hu hv,?_⟩⟩
  rw [norm_sub_rev]
  exact hh v u hv hu

def coneWeight (l : Fin n → Fin 2) (b : Body) (x : RealVector n) :=
  ‖x‖ * sectionVolume l b (ℝ ∙ x)

theorem coneWeight_smul (l : Fin n → Fin 2) (b : Body) (x : RealVector n) {t : ℝ}
    (ht : 0 < t) : coneWeight l b (t • x) = t * coneWeight l b x := by
  rw [coneWeight,coneWeight,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_assoc,
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht.ne')]

theorem coneWeight_lipschitz {l : Fin n → Fin 2} {i : Fin n} (hl : {k | l k = 0} = {i})
    (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |coneWeight l b x - coneWeight l b y| ≤ C * ‖x-y‖ := by
  obtain ⟨A,ha,hh⟩ := angular_lipschitz hl b
  let V := volume.real (closedBall (0 : SectionSpace l) (n+1:ℝ))
  have hp : 0 ≤ V := measureReal_nonneg
  refine ⟨2*A+V,by positivity,fun x y => ?_⟩
  have hv (x) : |sectionVolume l b (ℝ ∙ x)| ≤ V := sectionVolume_bound _ _ _
  have hz (x) : |coneWeight l b x| ≤ (2*A+V)*‖x‖ := by
    rw [coneWeight,abs_mul,abs_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hv x).trans (by linarith)) (norm_nonneg x)
  by_cases hx : x = 0
  · subst x
    simpa [coneWeight] using hz y
  by_cases hy : y = 0
  · subst y
    simpa [coneWeight] using hz x
  have he := hh _ _ (norm_normalize hx) (norm_normalize hy)
  rw [NormedSpace.normalize,NormedSpace.normalize,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hx))),
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hy)))] at he
  rw [show coneWeight l b x - coneWeight l b y =
    ‖x‖ * (sectionVolume l b (ℝ ∙ x) - sectionVolume l b (ℝ ∙ y)) +
    (‖x‖ - ‖y‖) * sectionVolume l b (ℝ ∙ y) by unfold coneWeight; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_norm]
  have h₁ := mul_le_mul_of_nonneg_left he (norm_nonneg x)
  have h₂ := mul_le_mul (abs_norm_sub_norm_le x y) (hv y) (abs_nonneg _) (norm_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left (normalize_distance (x := x) hy) ha
  unfold NormedSpace.normalize at h₃
  linarith

end
end Matrices

namespace Matrices
open MeasureTheory Submodule Filter Module Real Metric
open scoped Topology ENNReal Pointwise
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radCut (w : E → ℝ) := (closedBall 0 1).indicator w

omit [NormedSpace ℝ E] in
theorem radCut_change {w : E → ℝ} (hz : w 0 = 0) (hn : ∀ x, 0 ≤ w x)
    {C : ℝ} (hc : 0 ≤ C) (hw : ∀ x y, |w x - w y| ≤ C * ‖x-y‖)
    {δ : ℝ} (hd : 0 ≤ δ) {x y : E} (h : dist y x ≤ δ) :
    |radCut w y - radCut w x| ≤
      (closedBall 0 (1+δ)).indicator (fun _ => C*(1+δ)) x -
      (closedBall 0 (max 0 (1-δ))).indicator (fun _ => C) x := by
  have hb (z : E) : w z ≤ C * ‖z‖ := by
    have hh := hw z 0
    rwa [hz,sub_zero,sub_zero,abs_of_nonneg (hn z)] at hh
  have hu (z) : 0 ≤ radCut w z ∧ radCut w z ≤ C := by
    unfold radCut
    by_cases hm : z ∈ closedBall (0:E) 1
    · rw [Set.indicator_of_mem hm]
      exact ⟨hn z,(hb z).trans (mul_le_of_le_one_right hc (by simpa using hm))⟩
    rw [Set.indicator_of_notMem hm]
    exact ⟨le_rfl,hc⟩
  have hxy := abs_le.mp ((abs_norm_sub_norm_le y x).trans (dist_eq_norm y x ▸ h))
  by_cases hi : x ∈ closedBall (0:E) (max 0 (1-δ))
  · have hx : ‖x‖ ≤ max 0 (1-δ) := by simpa using hi
    have hx' : x ∈ closedBall (0:E) 1 := by simpa using hx.trans (max_le zero_le_one (by linarith))
    rw [Set.indicator_of_mem hi,Set.indicator_of_mem (closedBall_subset_closedBall
      (show 1 ≤ 1+δ by linarith) hx')]
    by_cases hy : y ∈ closedBall (0:E) 1
    · rw [radCut,Set.indicator_of_mem hy,Set.indicator_of_mem hx']
      exact (hw y x).trans ((mul_le_mul_of_nonneg_left ((dist_eq_norm y x).symm.trans_le h) hc).trans_eq (by ring))
    have hh : 1 < ‖y‖ := by simpa using hy
    have hx0 : x = 0 := norm_le_zero_iff.mp (by rcases le_max_iff.mp hx with h|h <;> linarith)
    rw [radCut,Set.indicator_of_notMem hy,Set.indicator_of_mem hx',hx0,hz,sub_zero,abs_zero]
    nlinarith
  rw [Set.indicator_of_notMem hi,sub_zero]
  by_cases ho : x ∈ closedBall (0:E) (1+δ)
  · rw [Set.indicator_of_mem ho]
    exact abs_sub_le_iff.mpr ⟨by nlinarith [(hu y).2,(hu x).1],by nlinarith [(hu y).1,(hu x).2]⟩
  have hx : 1+δ < ‖x‖ := by simpa using ho
  have hy : y ∉ closedBall (0:E) 1 := by simp; linarith
  have hx' : x ∉ closedBall (0:E) 1 := by simp; linarith
  rw [Set.indicator_of_notMem ho,radCut,Set.indicator_of_notMem hy,
    Set.indicator_of_notMem hx',sub_zero,abs_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

theorem closedBall_real_scale (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hr : 0 ≤ R) :
    μ.real (closedBall (0:E) R) = R^finrank ℝ E * μ.real (closedBall (0:E) 1) := by
  have he : R • closedBall (0:E) 1 = closedBall 0 R := by
    rw [_root_.smul_closedBall _ _ zero_le_one,smul_zero,Real.norm_eq_abs,abs_of_nonneg hr,mul_one]
  rw [← he,measureReal_def,Measure.addHaar_smul_of_nonneg μ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _),measureReal_def]

theorem radCut_integral_error {w : E → ℝ} (hz : w 0 = 0) (hn : ∀ x, 0 ≤ w x)
    {C : ℝ} (hc : 0 ≤ C) (hw : ∀ x y, |w x - w y| ≤ C * ‖x-y‖)
    {B δ : ℝ} (hd : 0 ≤ δ) (hb : δ ≤ B) (f : E → E) (hf : ∀ x, dist (f x) x ≤ δ)
    (hi : Integrable (fun x => radCut w (f x)) μ) :
    |(∫ x, radCut w (f x) ∂μ) - (∫ x, radCut w x ∂μ)| ≤
      (2* (finrank ℝ E:ℝ)+1)*(1+B)^finrank ℝ E * μ.real (closedBall (0:E) 1) * C * δ := by
  have hcont : Continuous w := by
    apply LipschitzWith.continuous (K := ⟨C,hc⟩)
    exact LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq,dist_eq_norm]; exact hw x y
  have hw' : Integrable (radCut w) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
  have hit (r a : ℝ) : Integrable ((closedBall (0:E) r).indicator (fun _ => a)) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const isBounded_closedBall.measure_lt_top.ne)
  rw [← integral_sub hi hw',← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (hi.sub hw').norm ((hit (1+δ) (C*(1+δ))).sub (hit (max 0 (1-δ)) C))
    (fun x => by rw [Pi.sub_apply,Real.norm_eq_abs]; exact radCut_change hz hn hc hw hd (hf x))).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (hit _ _) (hit _ _),integral_indicator_const _ measurableSet_closedBall,
    integral_indicator_const _ measurableSet_closedBall,smul_eq_mul,smul_eq_mul,
    closedBall_real_scale μ (by positivity : 0 ≤ 1+δ),closedBall_real_scale μ (le_max_left 0 (1-δ))]
  let d := finrank ℝ E
  have hM : 1 ≤ 1+B := by linarith
  have h₁ := pow_increment d (le_max_left 0 (1-δ)) (max_le (by linarith : 0 ≤ 1+δ) (by linarith))
    (by linarith : 1+δ ≤ 1+B) hM
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+δ) (by linarith : 1+δ ≤ 1+B) d
  have h₃ : (1+δ)^d * (1+δ) - (max 0 (1-δ))^d ≤ (2*(d:ℝ)+1)*(1+B)^d*δ := by
    have h₄ := mul_le_mul_of_nonneg_left (show 1+δ-max 0 (1-δ) ≤ 2*δ by linarith [le_max_right 0 (1-δ)])
      (show 0 ≤ (d:ℝ)*(1+B)^d by positivity)
    linarith [mul_le_mul_of_nonneg_right h₂ hd]
  have h₅ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (show 0 ≤ μ.real (closedBall (0:E) 1) from measureReal_nonneg) hc)
  unfold d at h₅
  linarith

end
end Matrices

namespace Matrices
open Matrix Submodule Module Metric MeasureTheory Real
noncomputable section

variable {n : ℕ}

theorem intVector_min {v : Fin n → ℤ} (h : v ≠ 0) : 1 ≤ ‖euclideanIntVector v‖ :=
  euclidean_integer_minimum (intVector_mem v) (intVector_ne h)

theorem lineVolume_eq (b : Body) {v : Fin n → ℤ} (h : PrimitiveVector v) :
    lineVolume b v = sectionVolume (lineLevel n) b (ℝ ∙ euclideanIntVector v) := by
  have hv : castRatVec (Fin n) v ≠ 0 := by
    intro he
    apply h.ne_zero
    apply castRatVec_injective
    simpa using he
  have hd : finrank ℝ (euclideanSpan (integerLine v)) = 1 :=
    (euclideanSpan_finrank _).trans (finrank_span_singleton hv)
  have he : (ℝ ∙ euclideanIntVector v) = euclideanSpan (integerLine v) :=
    Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem ..).mpr h.line_mem)
      ((finrank_span_singleton (intVector_ne h.ne_zero)).trans hd.symm)
  rw [he,lineVolume]

def vectorWeight (n : ℕ) (b : Body) (X : ℝ) :=
  ∑ v ∈ nonzeroVectors n X, coneWeight (lineLevel n) b (euclideanIntVector v)

def lineWeight (n : ℕ) (b : Body) (X : ℝ) :=
  ∑ v ∈ primitiveVectors n X, ‖euclideanIntVector v‖ * lineVolume b v

def harmonicLines (n : ℕ) (b : Body) (X : ℝ) :=
  ∑ v ∈ primitiveVectors n X, lineVolume b v / ‖euclideanIntVector v‖^n

theorem primitive_scale_unique {u v : Fin n → ℤ} (hu : PrimitiveVector u) (hv : PrimitiveVector v)
    {a b : ℕ} (ha : 0 < a) (he : (a:ℤ) • u = (b:ℤ) • v) : a = b ∧ u = v := by
  have hdiv {u v : Fin n → ℤ} (hu : PrimitiveVector u) {a b : ℕ}
      (he : (a:ℤ) • u = (b:ℤ) • v) : b ∣ a := by
    obtain ⟨w,hw⟩ := hu
    apply Int.natCast_dvd_natCast.mp
    refine ⟨∑ i, w i*v i,?_⟩
    calc
      (a:ℤ) = a * (∑ i, w i * u i) := by rw [hw,mul_one]
      _ = _ := by
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : (a:ℤ) * u i = (b:ℤ) * v i := congrFun he i
        rw [mul_left_comm,h,mul_left_comm]
  have h := Nat.dvd_antisymm (hdiv hv he.symm) (hdiv hu he)
  subst b
  refine ⟨rfl,?_⟩
  ext i
  exact mul_left_cancel₀ (show (a:ℤ) ≠ 0 by positivity) (show (a:ℤ)*u i = (a:ℤ)*v i from congrFun he i)

theorem vectorWeight_scales (n : ℕ) (b : Body) :
    vectorWeight n b = scaleSum (fun a => (a:ℝ)^1) (lineWeight n b) := by
  classical
  funext X
  let S := (Finset.Icc 1 ⌊X⌋₊).sigma (fun a => primitiveVectors n (X/a))
  let p := fun z : Σ _ : ℕ, Fin n → ℤ => (z.1:ℤ) • z.2
  have hh (z) (hz : z ∈ S) : 0 < z.1 ∧ PrimitiveVector z.2 ∧ ‖euclideanIntVector z.2‖ ≤ X / z.1 := by
    have hz := Finset.mem_sigma.mp hz
    exact ⟨(Finset.mem_Icc.mp hz.1).1,mem_primitiveVectors.mp hz.2⟩
  have he : (∑ z ∈ S, (z.1:ℝ) * (‖euclideanIntVector z.2‖ * lineVolume b z.2)) = vectorWeight n b X := by
    unfold vectorWeight
    apply Finset.sum_bij (fun z _ => p z)
    · intro z hz
      obtain ⟨hd,hv,hr⟩ := hh z hz
      have hp : (0:ℝ) < z.1 := by positivity
      unfold p; rw [mem_nonzeroVectors,intVector_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm]
      exact ⟨smul_ne_zero (by positivity) hv.ne_zero,(le_div_iff₀ hp).mp hr⟩
    · rintro ⟨a,u⟩ hu ⟨d,v⟩ hv he
      obtain ⟨rfl,rfl⟩ := primitive_scale_unique (hh _ hu).2.1 (hh _ hv).2.1 (hh _ hu).1 he
      rfl
    · intro v hv
      obtain ⟨hne,hr⟩ := mem_nonzeroVectors.mp hv
      obtain ⟨d,u,hd,hu,rfl⟩ := primitive_normalize v hne
      have hp : (0:ℝ) < d := by positivity
      rw [intVector_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm] at hr
      have hdx : (d:ℝ) ≤ X := (le_mul_of_one_le_left hp.le (intVector_min hu.ne_zero)).trans hr
      exact ⟨⟨d,u⟩,Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd,Nat.le_floor hdx⟩,
        mem_primitiveVectors.mpr ⟨hu,(le_div_iff₀ hp).mpr hr⟩⟩,rfl⟩
    · intro z hz
      obtain ⟨hd,hv,_⟩ := hh z hz
      unfold p
      rw [intVector_smul,coneWeight_smul _ _ _ (by positivity),coneWeight,lineVolume_eq b hv]
  rw [← he,scaleSum]
  unfold S
  simp only [Finset.sum_sigma,lineWeight,pow_one,Finset.mul_sum]

theorem lineWeight_vanish (n : ℕ) (b : Body) (X : ℝ) (hx : X < 1) : lineWeight n b X = 0 := by
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨hp,hr⟩ := mem_primitiveVectors.mp hv
  exact (hx.not_ge ((intVector_min hp.ne_zero).trans hr)).elim

end
end Matrices

namespace Matrices
open MeasureTheory Submodule Filter Module Real Metric Set
open scoped Topology ENNReal
noncomputable section

variable {n : ℕ}

def lineAngularMass (n : ℕ) (b : Body) : ℝ :=
  ∫ u : sphere (0 : RealVector n) 1, sectionVolume (lineLevel n) b (ℝ ∙ u.val)
    ∂(volume : Measure (RealVector n)).toSphere

theorem coneWeight_continuous (hn : 0 < n) (b : Body) : Continuous (coneWeight (lineLevel n) b) := by
  obtain ⟨C,hc,h⟩ := coneWeight_lipschitz (lineLevel_zero hn) b
  apply LipschitzWith.continuous (K := ⟨C,hc⟩)
  exact LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq,dist_eq_norm]; exact h x y

theorem lineAngular_continuous (hn : 0 < n) (b : Body) :
    Continuous (fun u : sphere (0 : RealVector n) 1 => sectionVolume (lineLevel n) b (ℝ ∙ u.val)) := by
  have hh := (coneWeight_continuous hn b).comp
    (continuous_subtype_val (p := fun u : RealVector n => u ∈ sphere (0 : RealVector n) 1))
  convert hh using 1
  funext u
  simp only [Function.comp_apply,coneWeight,norm_eq_of_mem_sphere u,one_mul]

theorem line_radial_integral (hn : 0 < n) (b : Body) :
    (∫ x, radCut (coneWeight (lineLevel n) b) x) = lineAngularMass n b / (n+1:ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  let L := coneWeight (lineLevel n) b
  let w := fun u : sphere (0 : RealVector n) 1 => sectionVolume (lineLevel n) b (ℝ ∙ u.val)
  have hnn (x) : 0 ≤ L x := mul_nonneg (norm_nonneg _) (sectionVolume_nonneg _ _ _)
  have hm : Measurable (radCut L) :=
    (coneWeight_continuous hn b).measurable.indicator measurableSet_closedBall
  have hh : ∀ᵐ x ∂volume, 0 ≤ radCut L x :=
    Eventually.of_forall (fun x => Set.indicator_nonneg (fun x _ => hnn x) x)
  have h₀ : (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (t^n)) = ENNReal.ofReal (1 / (n+1:ℝ)) := by
    have hc : Continuous (fun t : ℝ => t^n) := by fun_prop
    have h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ t^n := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using pow_nonneg ht.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc h,
      ← intervalIntegral.integral_of_le zero_le_one,integral_pow,one_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]
  have hi (u : sphere (0 : RealVector n) 1) :
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(n-1)) * ENNReal.ofReal (radCut L (t • u.val))) =
        ENNReal.ofReal (1 / (n+1:ℝ)) * ENNReal.ofReal (w u) := by
    rw [← h₀,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← Measure.restrict_restrict_of_subset (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1),
      ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := ht
    have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
    have he : ‖t • u.val‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hu,mul_one]
    by_cases h : t ≤ 1
    · rw [radCut,Set.indicator_of_mem (by simpa [he] using h : t • u.val ∈ closedBall 0 1),
        Set.indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨hp,h⟩),
        show L (t • u.val) = t * w u by unfold L; rw [coneWeight_smul _ _ _ hp,coneWeight,hu,one_mul],
        ENNReal.ofReal_mul hp.le,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
        ← pow_succ,Nat.sub_add_cancel hn]
    rw [radCut,Set.indicator_of_notMem (by simpa [he] using h : t • u.val ∉ closedBall 0 1),
      Set.indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun he => h he.2),ENNReal.ofReal_zero,mul_zero]
  have hw : ∀ᵐ u ∂(volume : Measure (RealVector n)).toSphere, 0 ≤ w u :=
    Eventually.of_forall (fun _ => sectionVolume_nonneg _ _ _)
  rw [integral_eq_lintegral_of_nonneg_ae hh hm.aestronglyMeasurable,
    lintegral_polar_addHaar _ hm.ennreal_ofReal,finrank_euclideanSpace_fin]
  simp_rw [hi]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    lineAngularMass,integral_eq_lintegral_of_nonneg_ae hw (lineAngular_continuous hn b).measurable.aestronglyMeasurable]
  ring

end
end Matrices

namespace Matrices
open MeasureTheory Submodule Filter Module Real Metric
open scoped Topology ENNReal
noncomputable section

variable {n : ℕ}

theorem line_cubature (hn : 0 < n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |normalizedSum (n+1) (vectorWeight n b) X - lineAngularMass n b / (n+1:ℝ)| ≤ C/X := by
  classical
  let L := euclideanIntegerLattice n
  obtain ⟨s,hm,hs,hb⟩ := full_bounded_cell L IsZLattice.span_top
  have hc' : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have he : volume s = 1 := by
    have hh := ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (exactCell_fundamental hs hm volume)
    unfold L at hh
    rw [euclideanIntegerLattice_covolume,measureReal_def] at hh
    exact (ENNReal.ofReal_toReal hb.measure_lt_top.ne).symm.trans (by rw [← hh,ENNReal.ofReal_one])
  obtain ⟨B,hB⟩ := hb.exists_norm_le
  obtain ⟨z,hz,_⟩ := hs 0
  have hp : 0 ≤ B := (norm_nonneg _).trans (hB _ hz)
  let w := coneWeight (lineLevel n) b
  obtain ⟨C,hC,hc⟩ := coneWeight_lipschitz (lineLevel_zero hn) b
  have hz' : w 0 = 0 := by simp [w,coneWeight]
  have hw (x) : 0 ≤ w x := mul_nonneg (norm_nonneg _) (sectionVolume_nonneg _ _ _)
  let V := volume.real (closedBall (0 : RealVector n) 1)
  have hv : 0 ≤ V := measureReal_nonneg
  refine ⟨(2*(n:ℝ)+1)*(1+B)^n * V * C * B,by positivity,fun X hx => ?_⟩
  have ht := zero_lt_one.trans_le hx
  let S := (nonzeroVectors n X).image euclideanIntVector
  have hi (y) (hy : y ∈ S) : y ∈ L.toAddSubgroup := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact intVector_mem v
  have hr (y : RealVector n) : X⁻¹ • y ∈ closedBall (0:RealVector n) 1 ↔ ‖y‖ ≤ X := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht,mul_one]
  have hfull (y) (hy : y ∈ L.toAddSubgroup) (hy' : radCut w (X⁻¹ • y) ≠ 0) : y ∈ S := by
    obtain ⟨v,hv⟩ := mem_realIntegerLattice.mp
      (show euclideanCoordinates n y ∈ realIntegerLattice n from hy)
    have hval : euclideanIntVector v = y := by
      rw [euclideanIntVector,hv,ContinuousLinearEquiv.symm_apply_apply]
    apply Finset.mem_image.mpr
    refine ⟨v,mem_nonzeroVectors.mpr ⟨?_,?_⟩,hval⟩
    · intro he'
      have hy0 : y = 0 := hval.symm.trans (by ext; simp [he',euclideanIntVector_apply])
      simp [hy0,radCut,hz'] at hy'
    rw [hval,← hr]
    exact Set.mem_of_indicator_ne_zero hy'
  obtain ⟨hit,heta⟩ := hs.step_integral hm he _ ht S hi hfull
  have hsum : (∑ y ∈ S, radCut w (X⁻¹ • y)) / X^(finrank ℝ (RealVector n)) =
      normalizedSum (n+1) (vectorWeight n b) X := by
    unfold S normalizedSum vectorWeight
    rw [Finset.sum_image intVector_injective.injOn,finrank_euclideanSpace_fin,Finset.sum_div,Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv' => ?_
    rw [radCut,Set.indicator_of_mem ((hr _).mpr (mem_nonzeroVectors.mp hv').2)]
    unfold w
    rw [coneWeight_smul _ _ _ (inv_pos.mpr ht),pow_succ]
    field_simp
  have h := radCut_integral_error hz' hw hC hc (div_nonneg hp ht.le)
    (div_le_self hp hx) _ (hs.sample_dist hB ht) hit
  rw [← hsum,← heta,← line_radial_integral hn b]
  rw [finrank_euclideanSpace_fin] at h
  exact h.trans_eq (by unfold V; ring)

end
end Matrices

namespace Matrices
open MeasureTheory Submodule Filter Module Real Metric
open scoped Topology ENNReal ArithmeticFunction.Moebius
noncomputable section

variable {n : ℕ}

theorem lineWeight_mobius (n : ℕ) (b : Body) :
    lineWeight n b = scaleSum (fun a => (μ a : ℝ) * (a:ℝ)^1) (vectorWeight n b) := by
  rw [vectorWeight_scales,scaleSum_inversion 1 (lineWeight_vanish n b)]

theorem lineWeight_rate (hn : 2 < n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |normalizedSum (n+1) (lineWeight n b) X -
        lineAngularMass n b / (n+1:ℝ) / realZetaNat n| ≤ C/X := by
  let L := lineAngularMass n b / (n+1:ℝ)
  obtain ⟨C,hC,h⟩ := line_cubature (by omega : 0 < n) b
  let B := C + |L|
  have hB : 0 ≤ B := by unfold B; positivity
  have hzero (X : ℝ) (hx : X < 1) : vectorWeight n b X = 0 := by
    rw [vectorWeight_scales,scaleSum_vanish _ _ hx]
  have hb (X : ℝ) (hx : 0 < X) : |normalizedSum (n+1) (vectorWeight n b) X - L| ≤ B/X := by
    rcases lt_or_ge X 1 with h₁|h₁
    · rw [normalizedSum,hzero X h₁,zero_div,zero_sub,abs_neg]
      exact (le_add_of_nonneg_left hC).trans (le_div_self hB hx h₁.le)
    exact (h X h₁).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hx.le)
  let w := fun a : ℕ => (μ a : ℝ) * (a:ℝ)^1
  let f := fun a : ℕ => w a / (a:ℝ)^(n+1)
  have he (a : ℕ) : |f a| ≤ 1 / (a:ℝ)^n := by
    unfold f w
    rw [mul_div_assoc,power_scale_weight (by omega : 1 < n+1),Nat.add_sub_cancel,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (a:ℝ)^n)]
    exact mul_le_of_le_one_left (by positivity)
      (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a)))
  have hs : Summable (fun a => |f a|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) he
    (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n))
  have hv : PowerLimit (n+1) (vectorWeight n b) L := by
    refine ⟨hzero,⟨B+|L|,by positivity,?_⟩,?_⟩
    · intro X
      rcases lt_or_ge X 1 with h₁|h₁
      · rw [normalizedSum,hzero X h₁,zero_div,abs_zero]; positivity
      have hh := (hb X (zero_lt_one.trans_le h₁)).trans (div_le_self hB h₁)
      have h' := (abs_sub_abs_le_abs_sub _ _).trans hh; linarith
    · apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero' (g := fun x : ℝ => B/x) (Eventually.of_forall fun _ => dist_nonneg)
        ((eventually_gt_atTop (0:ℝ)).mono fun x hx => ?_) (tendsto_const_nhds.div_atTop tendsto_id)
      rw [Real.dist_eq]
      exact hb x hx
  have hi := hv.scale (by omega) w hs
  rw [← lineWeight_mobius n b] at hi
  have hf := hi.forward (d := 1) (by omega)
  rw [← vectorWeight_scales,Nat.add_sub_cancel] at hf
  have hv' : (∑' a, f a) * L = L / realZetaNat n := by
    rw [eq_div_iff (realZetaNat_pos (by omega)).ne',mul_comm]
    exact tendsto_nhds_unique hf.limit hv.limit
  have hz := realZetaNat_pos (n := n-1) (by omega)
  refine ⟨realZetaNat (n-1) * B,by positivity,fun X hx => ?_⟩
  have hX := zero_lt_one.trans_le hx
  let g := fun a : ℕ => f a * normalizedSum (n+1) (vectorWeight n b) (X/a)
  let z := fun a : ℕ => (1 / (a:ℝ)^(n-1)) * (B/X)
  have hsum : Summable z := (Real.summable_one_div_nat_pow.mpr (by omega : 1 < n-1)).mul_right _
  have hle (a : ℕ) : ‖g a - f a * L‖ ≤ z a := by
    by_cases ha : a = 0
    · simp [g,z,f,ha,zero_pow (show n-1 ≠ 0 by omega)]
    have hp : (0:ℝ) < a := by positivity
    unfold g z
    rw [← mul_sub,Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul (he a) (hb _ (div_pos hX hp)) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_sub₀ _ hp.ne' (by omega : 1 ≤ n)]
    field_simp
  have hsum' := hsum.of_norm_bounded hle
  have hfl : Summable (fun a => f a * L) := hs.of_abs.mul_right _
  have hg : Summable g := by simpa using hsum'.add hfl
  change |normalizedSum (n+1) (lineWeight n b) X - L / realZetaNat n| ≤ _
  rw [lineWeight_mobius,scaleSum_tsum (by omega) hzero,← hv',← tsum_mul_right]
  change |(∑' a, g a) - ∑' a, f a * L| ≤ _
  rw [← hg.tsum_sub hfl,← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm hsum'.norm).trans
    (hsum'.norm.tsum_le_tsum hle hsum)).trans_eq (by unfold z realZetaNat; rw [tsum_mul_right]; ring)

end
end Matrices

namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ}

theorem line_partial_sum (n : ℕ) (b : Body) {X : ℝ} (hx : 1 ≤ X) :
    let f := fun t => (n+1:ℝ) * normalizedSum (n+1) (lineWeight n b) t / t
    IntervalIntegrable f volume 1 X ∧
    (∫ t in (1:ℝ)..X, f t) = harmonicLines n b X - normalizedSum (n+1) (lineWeight n b) X := by
  classical
  intro f
  let r := fun v : Fin n → ℤ => ‖euclideanIntVector v‖
  let g := fun v => (Ici (r v)).indicator
    (fun t : ℝ => r v * lineVolume b v * ((↑(n+1:ℕ):ℝ)/t^(n+1+1)))
  have hi (v) (_ : v ∈ primitiveVectors n X) :
      Integrable (g v) (volume.restrict (Icc 1 X)) :=
    ((binary_kernel_integrable (n+1) zero_lt_one).const_mul _).indicator measurableSet_Ici
  have he : f =ᵐ[volume.restrict (Icc 1 X)] (fun t => ∑ v ∈ primitiveVectors n X, g v t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hh : primitiveVectors n t = (primitiveVectors n X).filter (fun v => r v ≤ t) := by
      ext v
      simp only [mem_primitiveVectors,Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    simp only [f,normalizedSum,lineWeight,hh,Finset.sum_filter,g,r,Set.indicator,mem_Ici,
      Finset.sum_div,Finset.mul_sum,Nat.cast_add,Nat.cast_one]
    apply Finset.sum_congr rfl
    intro v _
    split <;> simp [pow_succ,div_eq_mul_inv]; ring
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx,
    intervalIntegral.integral_of_le hx,← integral_Icc_eq_integral_Ioc]
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ hi,harmonicLines,normalizedSum,lineWeight,
    Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hp,hr⟩ := mem_primitiveVectors.mp hv
  have h₁ : 1 ≤ r v := intVector_min hp.ne_zero
  have ht : Icc 1 X ∩ Ici (r v) = Icc (r v) X := by
    ext t
    simp only [mem_inter_iff,mem_Icc,mem_Ici]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h₁.trans h.1,h.2⟩,h.1⟩⟩
  unfold g
  have hpos := zero_lt_one.trans_le h₁
  rw [setIntegral_indicator measurableSet_Ici,ht,integral_const_mul,
    binary_kernel_integral (Nat.succ_pos n) hpos hr]
  change r v * lineVolume b v * (1/r v^(n+1) - 1/X^(n+1)) =
    lineVolume b v / r v^n - r v * lineVolume b v / X^(n+1)
  have := zero_lt_one.trans_le hx
  rw [pow_succ]
  field_simp

theorem harmonicLines_error (hn : 2 < n) (b : Body) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X →
      |harmonicLines n b X - (lineAngularMass n b / realZetaNat n) * log X| ≤ C := by
  let A := lineAngularMass n b / (n+1:ℝ) / realZetaNat n
  let p := (n+1:ℝ)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨B,hB,h⟩ := lineWeight_rate hn b
  refine ⟨p*B + B + |A|,by positivity,fun X hx => ?_⟩
  have ht := zero_lt_one.trans_le hx
  let f := fun t => p * normalizedSum (n+1) (lineWeight n b) t / t
  let g := fun t => p * A / t
  let F := fun t : ℝ => p*B*((↑(1:ℕ):ℝ)/t^(1+1))
  have hg : IntervalIntegrable g volume 1 X := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.div continuousOn_id (fun _ h => (zero_lt_one.trans_le h.1).ne')
  have hg' : (∫ t in (1:ℝ)..X, g t) = p * A * log X := by
    simp only [g,div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one ht,div_one]
  have hF : IntegrableOn F (Icc 1 X) := (binary_kernel_integrable 1 zero_lt_one).const_mul _
  have hF' : (∫ t in Icc (1:ℝ) X, F t) ≤ p*B := by
    unfold F
    rw [integral_const_mul,binary_kernel_integral zero_lt_one zero_lt_one hx,one_pow,div_one]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  obtain ⟨hf,hf'⟩ := line_partial_sum n b hx
  have hi : |(∫ t in (1:ℝ)..X, f t) - (∫ t in (1:ℝ)..X, g t)| ≤ p*B := by
    rw [← intervalIntegral.integral_sub hf hg,intervalIntegral.integral_of_le hx,
      ← integral_Icc_eq_integral_Ioc,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp (hf.sub hg)).norm hF ?_).trans hF')
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hpos := zero_lt_one.trans_le ht.1
    change ‖p * normalizedSum (n+1) (lineWeight n b) t / t - p * A / t‖ ≤ F t
    rw [← sub_div,← mul_sub,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hpos]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h t ht.1) hp.le) hpos.le).trans_eq ?_
    unfold F
    rw [Nat.cast_one]
    ring
  have he : p * A = lineAngularMass n b / realZetaNat n := by
    unfold A
    rw [← mul_div_assoc, mul_div_cancel₀ _ hp.ne']
  change |(∫ t in (1:ℝ)..X, (n+1:ℝ) * normalizedSum (n+1) (lineWeight n b) t / t) -
    (∫ t in (1:ℝ)..X, g t)| ≤ p*B at hi
  rw [hf',hg',he] at hi
  have hh : |normalizedSum (n+1) (lineWeight n b) X - A| ≤ B :=
    (h X hx).trans (div_le_self hB hx)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp hh).1,neg_abs_le A],
    by linarith [(abs_le.mp hi).2,(abs_le.mp hh).2,le_abs_self A]⟩

end
end Matrices

namespace Matrices
open Real MeasureTheory Set Submodule Module Metric Filter
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ}

def lineConstant (n : ℕ) (b : Body) :=
  ((n:ℝ)-1) * lineAngularMass n b / (2 * realZetaNat n)

theorem harmonicLines_scaled (hn : 2 < n) (b : Body) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → 1 ≤ c*T^(n-1) →
      |harmonicLines n b (c*T^(n-1)) / 2 - lineConstant n b * log T| ≤ C := by
  obtain ⟨B,hB,h⟩ := harmonicLines_error hn b
  let A := lineAngularMass n b / realZetaNat n
  refine ⟨B/2 + |A * log c/2|,by positivity,fun T ht hx => ?_⟩
  have hp := zero_lt_one.trans_le ht
  have he : harmonicLines n b (c*T^(n-1)) / 2 - lineConstant n b * log T =
      (harmonicLines n b (c*T^(n-1)) - A * log (c*T^(n-1)))/2 + A * log c/2 := by
    rw [log_mul hc.ne' (pow_pos hp _).ne',log_pow,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    unfold lineConstant A
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (h _ hx) (by norm_num)

theorem lineLevel_card (hn : 0 < n) : Fintype.card (FlagEntry (lineLevel n)) = n^2-n+1 := by
  let m : Fin 2 → ℕ := ![1,n-1]
  let i : Fin n := ⟨0,hn⟩
  have hm (j : Fin 2) : (Finset.univ.filter (fun u => lineLevel n u = j)).card = m j := by
    fin_cases j
    · have h : Finset.univ.filter (fun u => lineLevel n u = 0) = {i} := by
        ext u
        simp [lineLevel,i,Fin.ext_iff]
      change (Finset.univ.filter (fun u => lineLevel n u = 0)).card = 1
      rw [h,Finset.card_singleton]
    · have h : Finset.univ.filter (fun u => lineLevel n u = 1) = Finset.univ.erase i := by
        ext u
        by_cases he : u.val = 0 <;> simp [lineLevel,i,Fin.ext_iff,he]
      change (Finset.univ.filter (fun u => lineLevel n u = 1)).card = n-1
      rw [h,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  rw [flagEntry_card hm,upperPair_sum (fun i j => m i * m j)]
  simp [Finset.sum_filter,Fin.sum_univ_two,m]
  have hsq : n ≤ n^2 := by nlinarith
  rw [show 1+(n-1) = n by omega]
  omega

theorem lineAngularMass_ball (hn : 0 < n) :
    lineAngularMass n .ball = n * planeBall n * planeBall (n^2-n+1) := by
  have : NeZero n := ⟨hn.ne'⟩
  let i : Fin n := ⟨0,hn⟩
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  have hh (u : sphere (0:RealVector n) 1) :
      sectionVolume (lineLevel n) .ball (ℝ ∙ u.val) = planeBall (n^2-n+1) := by
    let e := localRotation (d i) u.val
    have he : e (d i) = u.val := localRotation_apply
      ((d.orthonormal.1 i).trans (norm_eq_of_mem_sphere u).symm)
    have h := sectionVolume_ball (lineLevel n) (rotationMatrix_orthogonal e)
    rw [sectionSpan_rotation,lineLevel_zero hn,Set.image_singleton,lineLevel_card hn] at h
    change sectionVolume (lineLevel n) .ball (ℝ ∙ e (d i)) = _ at h
    rwa [he] at h
  unfold lineAngularMass
  simp_rw [hh]
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.toSphere_apply_univ,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_natCast]
  rfl

theorem lineConstant_ball (hn : 0 < n) :
    lineConstant n .ball = n * ((n:ℝ)-1) * planeBall n * planeBall (n^2-n+1) / (2 * realZetaNat n) := by
  rw [lineConstant,lineAngularMass_ball hn]
  ring

theorem lineConstant_pos (hn : 1 < n) (b : Body) : 0 < lineConstant n b := by
  have hn' := Nat.zero_lt_of_lt hn
  have : NeZero n := ⟨hn'.ne'⟩
  have hh : lineAngularMass n .ball ≤ lineAngularMass n b := by
    unfold lineAngularMass
    exact integral_mono ((lineAngular_continuous hn' .ball).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((lineAngular_continuous hn' b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ => sectionVolume_ball_le _ _ _)
  rw [lineAngularMass_ball hn'] at hh
  have hp : 0 < lineAngularMass n b := lt_of_lt_of_le (mul_pos
    (mul_pos (by positivity) (planeBall_pos _)) (planeBall_pos _)) hh
  have hn'' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hz := realZetaNat_pos hn
  exact div_pos (mul_pos (sub_pos.mpr hn'') hp) (by positivity)

end
end Matrices
