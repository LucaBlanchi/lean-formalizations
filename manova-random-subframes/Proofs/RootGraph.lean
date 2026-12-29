module
public import Proofs.UnboundedPower
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments.UniformPower
open Real MeasureTheory Finset Function
open scoped NNReal
open Matrix
open scoped ComplexOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {γ p h δ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ] {b : ℝ≥0}
open Filter Topology

def region (δ : ℝ) : Set (ℝ × ℝ) :=
  {u | u.1 ∈ Set.Icc δ (1-δ) ∧ u.2 ∈ Set.Icc 0 1 ∧ u.2 ≤ u.1}

def graph (μ : Measure ℝ≥0) (δ : ℝ) : Set (ℝ × ℝ) :=
  {u ∈ region δ | (∫ x, proxy u.1 u.2 x ∂μ) = u.2}

abbrev Point (μ : Measure ℝ≥0) (δ : ℝ) := ↥(graph μ δ)

theorem graph_compact (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] (hd : 0 < δ) :
    CompactSpace (Point μ δ) := by
  have hr : IsCompact (region δ) := by
    have hh := (isCompact_Icc (a:=δ) (b:=1-δ)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    convert hh.inter_right (isClosed_le continuous_snd continuous_fst) using 1
    ext x; exact and_assoc.symm
  have hc : ContinuousOn (fun u : ℝ × ℝ => ∫ x, proxy u.1 u.2 x ∂μ) (region δ) := by
    refine continuousOn_of_dominated (bound:=fun _ => 1)
      (fun u hu => (proxy_integrable (hd.trans_le hu.1.1) (hu.1.2.trans_lt (by linarith)) hu.2.2).aestronglyMeasurable)
      (fun u hu => Filter.Eventually.of_forall fun x =>
        (proxy_bounded (hd.trans_le hu.1.1) (hu.1.2.trans_lt (by linarith)) hu.2.2 x).2)
      (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun u hu =>
      (proxy_den (hd.trans_le hu.1.1) (hu.1.2.trans_lt (by linarith)) hu.2.2 x).ne')
  apply isCompact_iff_compactSpace.mp
  let _ := isCompact_iff_compactSpace.mp hr
  have he := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc)
    (continuous_snd.comp (continuous_subtype_val (p := fun v => v ∈ region δ)))
  convert he.isCompact.image continuous_subtype_val using 1
  ext u
  exact ⟨fun h => ⟨⟨u,h.1⟩,h.2,rfl⟩,by rintro ⟨v,hv,rfl⟩;exact ⟨v.property,hv⟩⟩

def ratio (u : Point μ δ) := u.val.1
def value (u : Point μ δ) := u.val.2
def root (u : Point μ δ) := Real.toNNReal (ratio u*value u/(ratio u-value u))
def phase (u : Point μ δ) := ratio u / (ratio u+root u)

theorem parameters (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) (u : Point μ δ) :
    0 < ratio u ∧ ratio u < 1 ∧ 0 < value u ∧ value u < ratio u := by
  obtain ⟨⟨hg,hy,hv⟩,he⟩ := u.property
  have hg1 := hd.trans_le hg.1
  have hg2 := hg.2.trans_lt (by linarith : 1-δ < 1)
  refine ⟨hg1,hg2,hy.1.lt_of_ne ?_,hv.lt_of_ne ?_⟩
  · intro h
    change 0 = u.val.2 at h
    rw [← h] at he
    have hz : 0 < ∫ x, proxy u.val.1 0 x ∂μ := by
      refine (integral_pos_iff_support_of_nonneg (fun x => (proxy_bounded hg1 hg2 hg1.le x).1)
        (proxy_integrable hg1 hg2 hg1.le)).mpr (lt_of_lt_of_le hm (measure_mono ?_))
      intro x hx
      have hh : (0:ℝ) < x := hx
      exact (div_pos (mul_pos (sub_pos.mpr hg1) hh) (proxy_den hg1 hg2 hg1.le x)).ne'
    exact hz.ne' he
  intro h
  change u.val.2 = u.val.1 at h
  rw [h] at he
  simp [proxy] at he
  exact hg1.ne he


omit [IsProbabilityMeasure μ] in
theorem ratio_cont : Continuous (ratio (μ:=μ) (δ:=δ)) :=
  continuous_fst.comp continuous_subtype_val

omit [IsProbabilityMeasure μ] in
theorem value_cont : Continuous (value (μ:=μ) (δ:=δ)) :=
  continuous_snd.comp continuous_subtype_val

theorem root_pos (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) (u : Point μ δ) : 0 < root u := by
  obtain ⟨hg,_,hy,h⟩ := parameters hd hm u
  exact Real.toNNReal_pos.mpr (div_pos (mul_pos hg hy) (sub_pos.mpr h))

theorem root_cont (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) :
    Continuous (root (μ:=μ) (δ:=δ)) := by
  exact continuous_real_toNNReal.comp ((ratio_cont.mul value_cont).div
    (ratio_cont.sub value_cont) (fun u => (sub_pos.mpr (parameters hd hm u).2.2.2).ne'))

theorem phase_cont (hd : 0 < δ) (hm : 0 < μ {x | 0 < x}) :
    Continuous (phase (μ:=μ) (δ:=δ)) :=
  ratio_cont.div (ratio_cont.add (NNReal.continuous_coe.comp (root_cont hd hm)))
    (fun u => (add_pos_of_pos_of_nonneg (parameters hd hm u).1 (root u).2).ne')

theorem locate (hd : 0 < δ) (hg : γ ∈ Set.Icc δ (1-δ)) (hb : 0 < b)
    (hc : ∫ t, centred (γ/(γ+b)) b t ∂μ = 0) :
    ∃ u : Point μ δ, ratio u = γ ∧ root u = b := by
  have hg1 := hd.trans_le hg.1
  have hg2 := hg.2.trans_lt (by linarith : 1-δ < 1)
  obtain ⟨hp,_,hq,hr⟩ := root_parameters hg1 hg2 hb rfl
  let y := γ/(γ+b)*b
  have hy : 0 < y := mul_pos hp hb
  refine ⟨⟨(γ,y),⟨hg,⟨hy.le,hr.le⟩,hq.le⟩,(proxy_centred hg1 hg2 hb rfl).mpr hc⟩,rfl,?_⟩
  apply NNReal.eq
  change (Real.toNNReal (γ*y/(γ-y)) : ℝ) = b
  rw [Real.coe_toNNReal _ (div_pos (mul_pos hg1 hy) (sub_pos.mpr hq)).le,
    div_eq_iff (sub_pos.mpr hq).ne']
  have hb' : (0:ℝ) < b := hb
  unfold y;field_simp;ring

theorem bounded_pos {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, f x ∈ Set.Icc a b := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hf.continuousOn
  obtain ⟨N,hN⟩ := isCompact_univ.bddAbove_image
    (hf.inv₀ (fun x => (hp x).ne')).continuousOn
  have hn : 0 < max N 1 := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨(max N 1)⁻¹,max M 1,inv_pos.mpr hn,zero_lt_one.trans_le (le_max_right ..),fun x =>
    ⟨?_,(hM ⟨x,Set.mem_univ _,rfl⟩).trans (le_max_left ..)⟩⟩
  exact (inv_le_comm₀ hn (hp x)).mpr ((hN ⟨x,Set.mem_univ _,rfl⟩).trans (le_max_left ..))

end ManovaMoments.UniformPower
