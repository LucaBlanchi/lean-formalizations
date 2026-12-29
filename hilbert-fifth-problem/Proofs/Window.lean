module
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]


omit [T2Space G] in theorem tube {K W O : Set G} (k : IsCompact K) (w : IsCompact W)
    (ho : IsOpen O) (sub : W ⊆ O) :
    ∀ᶠ g in 𝓝 (1:G), ∀ x ∈ K, (g*x) • W ⊆ x • O := by
  let f (z : G × G × G) := z.2.1⁻¹ * ((z.1*z.2.1)*z.2.2)
  have hc : Continuous f := by unfold f; fun_prop
  have hh : {(1:G)} ×ˢ (K ×ˢ W) ⊆ f ⁻¹' O := by
    rintro ⟨_,x,y⟩ ⟨rfl,_,hy⟩
    simpa [f] using sub hy
  obtain ⟨u,v,hu,_,hu',hv',h⟩ :=
    generalized_tube_lemma isCompact_singleton (k.prod w) (ho.preimage hc) hh
  filter_upwards [hu.mem_nhds (hu' rfl)] with g hg x hx
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,h (show (g,x,y) ∈ u ×ˢ v from ⟨hg,hv' ⟨hx,hy⟩⟩),by simp [f,smul_eq_mul]⟩

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
local notation "μ" => (Measure.haar : Measure G)


def avg (W : Set G) (f : G → ℝ) (x : G) := ∫ y in x • W, f y ∂μ

omit [T2Space G] in theorem size (x : G) (W : Set G) : (μ).real (x • W) = (μ).real W := by
  rw [Measure.real_def,measure_smul,Measure.real_def]

theorem near {W O : Set G} (w : IsCompact W) (ho : μ O < ∞)
    {x y : G} (h : x • W ⊆ y • O) {f : G → ℝ} (hf : Measurable f)
    {D : ℝ} (d : ∀ z, |f z| ≤ D) :
    |avg O f y - avg W f x| ≤ D * ((μ).real O - (μ).real W) := by
  have p : μ (y • O) < ∞ := by rwa [measure_smul]
  have i : IntegrableOn f (y • O) μ := Measure.integrableOn_of_bounded p.ne
    hf.aestronglyMeasurable (M:=D) (Eventually.of_forall fun z => by simpa using d z)
  have m := (w.smul x).measurableSet
  have k := norm_setIntegral_le_of_norm_le_const
    ((measure_mono (sdiff_subset (s := y • O) (t := x • W))).trans_lt p)
    (f:=f) (C:=D) (fun z _ => by simpa using d z)
  rwa [setIntegral_sdiff m i h,Real.norm_eq_abs,measureReal_sdiff h m p.ne,size,size] at k

theorem translation {K W : Set G} (k : IsCompact K) (w : IsCompact W)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ g in 𝓝 (1:G), ∀ x ∈ K, ∀ (f : G → ℝ), Measurable f →
      ∀ D : ℝ, (∀ z, |f z| ≤ D) → |avg W f (g*x) - avg W f x| ≤ ε*D := by
  have hw : μ W ≠ ∞ := w.measure_lt_top.ne
  obtain ⟨O,s,o,r⟩ := W.exists_isOpen_lt_add hw (ENNReal.ofReal_pos.mpr (half_pos p)).ne'
  have h : μ O < ∞ := r.trans_le (le_of_lt (ENNReal.add_lt_top.mpr ⟨hw.lt_top,ENNReal.ofReal_lt_top⟩))
  have b := (ENNReal.toReal_lt_toReal h.ne (ne_of_lt (ENNReal.add_lt_top.mpr
    ⟨hw.lt_top, ENNReal.ofReal_lt_top⟩))).mpr r
  rw [ENNReal.toReal_add hw ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (half_pos p).le] at b
  change (μ).real O < (μ).real W + ε/2 at b
  filter_upwards [tube k w o s] with g hg x hx f hf D d
  have i : x • W ⊆ x • O := Set.image_mono s
  have l := near w h (hg x hx) hf d
  have u := near w h i hf d
  rw [abs_le] at l u ⊢
  have v := mul_le_mul_of_nonneg_left b.le ((abs_nonneg _).trans (d 1))
  constructor <;> linarith
theorem shift {W : Set G} (w : IsCompact W) (f : G → ℝ) (q x : G) :
    avg W f (q*x) = avg W (fun y => f (q*y)) x := by
  unfold avg
  rw [← integral_indicator (w.smul (q*x)).measurableSet,
    ← integral_indicator (w.smul x).measurableSet,← integral_mul_left_eq_self _ q]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have e : q*y ∈ (q*x) • W ↔ y ∈ x • W := by
    constructor
    · rintro ⟨z,hz,h⟩
      simp only [smul_eq_mul,mul_assoc] at h
      exact ⟨z,hz,mul_left_cancel h⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,mul_assoc _ _ _⟩
  simp only [Set.indicator,e]

omit [T2Space G] in theorem av_bound {W : Set G} (w : IsCompact W) (f : G → ℝ)
    (b : ∀ x, |f x| ≤ 1) (x : G) : |avg W f x| ≤ (μ).real W := by
  have m : μ (x • W) < ∞ := (w.smul x).measure_lt_top
  simpa [size,avg] using norm_setIntegral_le_of_norm_le_const m
    (f:=f) (C:=1) (fun z _ => by simpa using b z)

theorem diff {W : Set G} (w : IsCompact W) (f : G → ℝ)
    (b : ∀ x, |f x| ≤ 1) (m : Measurable f) (q x : G) :
    avg W f (q*x) - avg W f x = avg W (fun y => f (q*y)-f y) x := by
  rw [shift w]
  have z (g : G → ℝ) (hg : Measurable g) (bg : ∀ y, |g y| ≤ 1) : IntegrableOn g (x • W) μ :=
    Measure.integrableOn_of_bounded (w.smul x).measure_lt_top.ne hg.aestronglyMeasurable
      (M:=1) (Eventually.of_forall fun y => by simpa using bg y)
  exact (integral_sub (z (fun y => f (q*y)) (m.comp (continuous_const.mul continuous_id).measurable)
    (fun y => b _)) (z _ m b)).symm

end Gleason
