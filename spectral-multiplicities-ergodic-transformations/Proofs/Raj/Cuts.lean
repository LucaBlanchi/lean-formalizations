module
public import Proofs.Raj.UniformCircle

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate

def below (b : ℝ) : Set Circle := {x | coord x ≤ b}
lemma below_meas (b : ℝ) : MeasurableSet (below b) :=
  (isClosed_le cont_coord continuous_const).measurableSet

lemma below_mono : Monotone below := fun _ _ h _ hx => le_trans hx h

lemma below_low : below (-2) = ∅ := by
  ext x
  have H := Complex.abs_re_le_norm (x:ℂ)
  rw [Circle.norm_coe] at H
  simp [below,coord,show ¬ (x:ℂ).re ≤ -2 from by linarith [(abs_le.mp H).1]]

lemma below_high : below 2 = Set.univ := by
  ext x
  have H := Complex.abs_re_le_norm (x:ℂ)
  rw [Circle.norm_coe] at H
  simp [below,coord,show (x:ℂ).re ≤ 2 from by linarith [(abs_le.mp H).2]]

lemma quantile (σ : Measure Circle) [IsProbabilityMeasure σ] [NullSingletonClass σ]
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) : ∃ t, σ.real (below t) = v := by
  let f (t : ℝ) := σ.real (below t)
  have hc : ContinuousOn f (Set.Icc (-2:ℝ) 2) := by
    let τ := σ.map coord
    have : NullSingletonClass τ := ⟨fun x => by
      rw [show τ = σ.map coord from rfl, Measure.map_apply cont_coord.measurable (measurableSet_singleton x)]
      exact coord_null σ _⟩
    have : IsFiniteMeasure τ := by unfold τ; infer_instance
    have H := (integrable_const (μ:=τ) (1:ℝ)).integrableOn (s:=Set.Iic 2)
    apply (H.continuousOn_Iic_primitive_Iic.mono Set.Icc_subset_Iic_self).congr
    intro x _
    simp [f,τ,Measure.real,Measure.map_apply cont_coord.measurable measurableSet_Iic,below,
      Set.preimage]
  apply Set.mem_range.mp
  apply Set.image_subset_range f (Set.Icc (-2:ℝ) 2)
  apply intermediate_value_Icc (by norm_num : (-2:ℝ) ≤ 2) hc
  simpa [f,below_low,below_high] using hv

variable {k : ℕ}

structure Cuts (σ : Measure Circle) (k : ℕ) where
  t : ℕ → ℝ
  start : t 0 = -2
  finish : t k = 2
  mass : ∀ i ≤ k, σ.real (below (t i)) = i / (k:ℝ)

lemma cuts (σ : Measure Circle) [IsProbabilityMeasure σ] [NullSingletonClass σ]
    (hk : 0 < k) : Nonempty (Cuts σ k) := by
  choose t ht using fun i : ℕ => fun h : i ≤ k => quantile σ (v:=i/(k:ℝ))
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩
  let u := fun i => if i = 0 then (-2:ℝ) else if h : i < k then t i h.le else 2
  refine ⟨u,by simp [u],by simp [u,hk.ne'],fun i hi => ?_⟩
  by_cases he : i = 0
  · simp [he,u,below_low]
  rcases hi.eq_or_lt with rfl|hl
  · simp [u,he,below_high]
  simpa [u,he,hl] using ht i hi

namespace Cuts

variable {σ : Measure Circle} [IsProbabilityMeasure σ] (c : Cuts σ k)

def bin (i : Fin k) := below (c.t (i.val+1)) \ below (c.t i.val)

omit [IsProbabilityMeasure σ] in
lemma measurable (i : Fin k) : MeasurableSet (c.bin i) := (below_meas _).diff (below_meas _)

lemma mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ k) :
    below (c.t i) ⊆ below (c.t j) := by
  rcases h.eq_or_lt with rfl|hlt
  · exact Set.Subset.rfl
  apply below_mono
  by_contra! e
  have H := measureReal_mono (μ:=σ) (below_mono e.le)
  rw [c.mass _ hj,c.mass _ (hlt.le.trans hj)] at H
  exact (not_le_of_gt (div_lt_div_of_pos_right (by exact_mod_cast hlt : (i:ℝ) < j)
    (Nat.cast_pos.mpr (by omega : 0 < k)))) H

lemma disj : Pairwise (Disjoint on c.bin) := by
  suffices ∀ i j : Fin k, i < j → Disjoint (c.bin i) (c.bin j) from
    fun i j h => (lt_or_gt_of_ne h).elim (this i j) (fun e => (this j i e).symm)
  intro i j h
  exact Set.disjoint_left.mpr fun _ hi hj => hj.2 (c.mono h (Nat.le_of_lt j.isLt) hi.1)

lemma size (i : Fin k) : σ.real (c.bin i) = 1/(k:ℝ) := by
  rw [bin,measureReal_sdiff (c.mono (Nat.le_succ _) i.isLt) (below_meas _),
    c.mass _ i.isLt,c.mass _ i.isLt.le]
  push_cast;ring

omit [IsProbabilityMeasure σ] in
lemma cover : ⋃ i, c.bin i = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro x
  have H : ∃ n : ℕ, x ∈ below (c.t n) := ⟨k,by rw [c.finish,below_high];trivial⟩
  have hp := Nat.find_spec H
  have hl := Nat.find_min' H (m:=k) (by rw [c.finish,below_high];trivial)
  have hn : Nat.find H ≠ 0 := by intro e; rw [e,c.start,below_low] at hp;exact hp
  refine Set.mem_iUnion.mpr ⟨⟨Nat.find H - 1,by omega⟩,?_⟩
  exact ⟨by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find H)] using hp,
    Nat.find_min H (m:=Nat.find H - 1) (by omega)⟩

end Cuts

end SpectralMultiplicity.Raj
