module
public import Proofs.Raj.Sample
public import Proofs.Raj.Haar

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {μ : Measure Torus} [IsProbabilityMeasure μ] {N : ℕ} {e : ℝ}

variable {C δ : ℝ} {k : ℕ}

omit [IsProbabilityMeasure μ] in
lemma small (hC : μ ≤ ENNReal.ofReal C • haar) (h : 0 < C) (_hδ : 0 < δ)
    {a : ℤ} (ha : a ≠ 0) (t : Torus) :
    μ {x | dist (a • x) t ≤ δ} ≤ ENNReal.ofReal (C * (2 * δ)) := by
  apply (hC _).trans
  change ENNReal.ofReal C * haar ((fun x : Torus => a • x) ⁻¹' closedBall t δ) ≤ _
  rw [(measurePreserving_zsmul haar ha).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    ENNReal.ofReal_mul h.le,haar,volume_closedBall]
  gcongr
  exact min_le_right _ _

def combo (a : Fin k → ℤ) (x : Fin k → Torus) := ∑ i, a i • x i

lemma avoid (hC : μ ≤ ENNReal.ofReal C • haar) (h : 0 < C) (_hδ : 0 < δ)
    (a : Fin k → ℤ) (i : Fin k) (ha : a i ≠ 0) (t : Torus)
    (j : Fin k → Fin N) (hj : Injective j) :
    (iid μ N).real {s | dist (combo a (s ∘ j)) t ≤ δ} ≤ C*(2*δ) := by
  cases N with
  | zero => exact Fin.elim0 (j i)
  | succ N =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => Torus) (j i)).symm
    let B : Set (Fin (N+1) → Torus) := {s | dist (combo a (s ∘ j)) t ≤ δ}
    have hb : MeasurableSet B := by
      apply IsClosed.measurableSet
      apply isClosed_le _ continuous_const
      unfold combo; simp only [Function.comp_apply]; fun_prop
    have mp : MeasurePreserving e (μ.prod (iid μ N)) (iid μ (N+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ => μ) (j i)).symm
    change ((iid μ (N+1)) B).toReal ≤ _
    rw [← mp.measure_preimage hb.nullMeasurableSet,prod_apply_symm (e.measurable hb)]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    apply le_trans _ (show (∫⁻ _ : Fin N → Torus, ENNReal.ofReal (C*(2*δ)) ∂iid μ N) ≤ _
      by simp)
    apply lintegral_mono
    intro v
    let u := ∑ l ∈ univ.erase i, a l • e (0,v) (j l)
    apply le_trans _ (small hC h _hδ ha (t-u))
    apply measure_mono
    intro x hx
    change dist (combo a (e (x,v) ∘ j)) t ≤ δ at hx
    have eq : combo a (e (x,v) ∘ j) = a i • x + u := by
      unfold combo u
      rw [← add_sum_erase _ _ (mem_univ i)]
      congr 1
      · simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      apply sum_congr rfl
      intro l hl
      have ne := hj.ne (mem_erase.mp hl).1
      obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq ne
      simp only [comp_apply,← hz,e,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_apply_succAbove]
    change dist (a i • x) (t-u) ≤ δ
    rw [eq,dist_eq_norm] at hx
    rw [dist_eq_norm,show a i • x - (t-u) = a i • x + u - t by abel]
    exact hx

lemma random_avoid (hC : μ ≤ ENNReal.ofReal C • haar) (h : 0 < C) (_hδ : 0 < δ)
    (a : Fin k → ℤ) (i : Fin k) (ha : a i ≠ 0) (t : Torus) :
    (iid μ N).real {s | ∃ j : Fin k → Fin N, Injective j ∧ dist (combo a (s ∘ j)) t ≤ δ} ≤
      (N : ℝ)^k * (C*(2*δ)) := by
  let B (j : Fin k → Fin N) := {s | Injective j ∧ dist (combo a (s ∘ j)) t ≤ δ}
  apply le_trans _ (show (∑ _ : Fin k → Fin N, C*(2*δ)) ≤ _ by simp)
  refine le_trans (b := ∑ j, (iid μ N).real (B j)) ?_ ?_
  · exact by rw [show {s | ∃ j : Fin k → Fin N, Injective j ∧ dist (combo a (s ∘ j)) t ≤ δ} = ⋃ j, B j by ext; simp [B]]
             exact measureReal_iUnion_fintype_le B
  apply sum_le_sum
  intro j _
  by_cases hj : Injective j
  · simp only [B,hj,true_and]; exact avoid hC h _hδ a i ha t j hj
  · simp only [B,hj,false_and,Set.ofPred_false,measureReal_empty]
    positivity

end SpectralMultiplicity.Raj
