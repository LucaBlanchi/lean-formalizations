module
public import Proofs.Raj.Restriction
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {N : ℕ} {e : ℝ}

lemma pieces [NullSingletonClass μ] {K : Set Torus} (hc : IsClosed K)
    (hk : ∀ᵐ x ∂μ, x ∈ K) :
    ∃ B : ℕ → Set Torus, (∀ i, IsCompact (B i) ∧ B i ⊆ K ∧ 0 < μ (B i)) ∧
      Pairwise (Disjoint on B) := by
  have hs : ∀ᵐ x ∂μ, x ∈ μ.support := support_mem_ae
  obtain ⟨x,hx⟩ := hs.exists
  let D := {r : ℝ // 0 < r}
  let A (r t : D) := K ∩ {y | t.val ≤ dist y x ∧ dist y x ≤ r.val}
  have step (r : D) : ∃ t : D, t.val < r.val ∧ 0 < μ (A r t) := by
    have H := (mem_support_iff_forall _).mp hx _ (ball_mem_nhds x r.property)
    obtain ⟨y,hy,hsy,hne⟩ := exists_mem_of_measure_ne_zero_of_ae H.ne'
      (ae_restrict_of_ae (hs.and (μ.ae_ne x)))
    have hd := dist_pos.mpr hne
    let t : D := ⟨dist y x / 2,half_pos hd⟩
    have hlt : t.val < dist y x := half_lt_self hd
    refine ⟨t,hlt.trans (mem_ball.mp hy),?_⟩
    have hU : {z | t.val < dist z x} ∩ ball x r.val ∈ 𝓝 y :=
      inter_mem ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hlt)
        (isOpen_ball.mem_nhds hy)
    apply ((mem_support_iff_forall _).mp hsy _ hU).trans_le
    apply measure_mono_ae
    filter_upwards [hk] with z hz using fun hu => ⟨hz,le_of_lt hu.1,(mem_ball.mp hu.2).le⟩
  let R : ℕ → D := Nat.rec ⟨1,one_pos⟩ fun _ r => (step r).choose
  have h (i : ℕ) : (R (i+1)).val < (R i).val ∧ 0 < μ (A (R i) (R (i+1))) :=
    (step (R i)).choose_spec
  have lt := strictAnti_nat_of_succ_lt (f:=fun i => (R i).val) fun i => (h i).1
  let B (i : ℕ) := A (R (2*i)) (R (2*i+1))
  refine ⟨B,fun i => ⟨?_,Set.inter_subset_left,(h _).2⟩,?_⟩
  · apply IsClosed.isCompact
    exact hc.inter ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const))
  · have aux (i j : ℕ) (hij : i < j) : Disjoint (B i) (B j) := by
      apply Set.disjoint_left.mpr
      intro z hi hj
      exact (lt (show 2*i+1 < 2*j by omega)).not_ge (hi.2.1.trans hj.2.2)
    intro i j hij
    exact (lt_or_gt_of_ne hij).elim (aux i j) (fun h => (aux j i h).symm)

end SpectralMultiplicity.Raj
