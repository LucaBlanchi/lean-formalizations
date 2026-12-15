module

public import Matrices.BinaryRiemann
public import Matrices.BinaryBoundary

@[expose] public section


namespace Matrices
open MeasureTheory Submodule Filter Module Real
open scoped Topology ENNReal
noncomputable section
variable {n : ℕ}

def BinaryRegular (Y : ℝ) (p : PlanePair n) : Prop :=
  p.1 ≠ 0 ∧ 2 * |inner ℝ p.1 p.2| ≠ ‖p.1‖^2 ∧ ‖p.1‖ ≠ ‖p.2‖ ∧
  binaryArea p.1 p.2 ≠ 1 ∧ binaryArea p.1 p.2 ≠ Y * ‖p.1‖^2

theorem binaryRegular_ae (hn : 2 ≤ n) (Y : ℝ) :
    ∀ᵐ p : PlanePair n, BinaryRegular Y p := by
  let V := EuclideanSpace ℝ (Fin n)
  have hd : 2 ≤ finrank ℝ V := by simpa [V] using hn
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae]
  · have hu : ∀ᵐ u : V, u ≠ 0 := by simp [ae_iff]
    filter_upwards [hu] with u hu
    have hh : ∀ᵐ v : V, ‖u‖ ≠ ‖v‖ := by
      rw [ae_iff]
      simpa [Metric.sphere,dist_zero_right,eq_comm] using Measure.addHaar_sphere (volume : Measure V) 0 ‖u‖
    filter_upwards [hh,ae_inner_ne hu (‖u‖^2/2),ae_inner_ne hu (-(‖u‖^2/2)),
      ae_binaryArea_ne hd hu 1,ae_binaryArea_ne hd hu (Y*‖u‖^2)] with v hv h₁ h₂ h₃ h₄
    refine ⟨hu,?_,hv,h₃,h₄⟩
    change 2 * |inner ℝ u v| ≠ ‖u‖^2
    rcases le_total 0 (inner ℝ u v) with h|h
    · rw [abs_of_nonneg h]; intro he; exact h₁ (by linarith)
    · rw [abs_of_nonpos h]; intro he; exact h₂ (by linarith)
  · unfold BinaryRegular binaryArea
    simp only [Set.ofPred_and]
    repeat' first | apply MeasurableSet.inter | exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet

def binaryDomain (Y : ℝ) (p : PlanePair n) : Prop :=
  BinaryReduced p.1 p.2 ∧ binaryArea p.1 p.2 ≤ 1 ∧ binaryArea p.1 p.2 < Y * ‖p.1‖^2

open scoped Classical in
def binaryCut (Y : ℝ) (strict : Bool) (w : PlanePair n → ℝ) (p : PlanePair n) :=
  if binaryDomain Y p ∧ (strict = true → BinaryStrict p.1 p.2) then w p else 0

private theorem fixed_order {A : Type*} [TopologicalSpace A] {f g : A → ℝ} (hf : Continuous f)
    (hg : Continuous g) {x : A} (h : f x ≠ g x) :
    ∀ᶠ y in 𝓝 x, (f y ≤ g y ↔ f x ≤ g x) ∧ (f y < g y ↔ f x ≤ g x) := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [hf.continuousAt.eventually_lt hg.continuousAt h] with y hy
    exact ⟨iff_of_true hy.le h.le,iff_of_true hy h.le⟩
  · filter_upwards [hg.continuousAt.eventually_lt hf.continuousAt h] with y hy
    exact ⟨iff_of_false hy.not_ge h.not_ge,iff_of_false hy.not_gt h.not_ge⟩

theorem BinaryRegular.membership {Y : ℝ} {p : PlanePair n} (hp : BinaryRegular Y p) (strict : Bool) :
    ∀ᶠ q in 𝓝 p, (binaryDomain Y q ∧ (strict = true → BinaryStrict q.1 q.2)) ↔ binaryDomain Y p := by
  obtain ⟨hu,hs,hl,h₁,h₂⟩ := hp
  have ha : Continuous (fun q : PlanePair n => binaryArea q.1 q.2) := by unfold binaryArea; fun_prop
  filter_upwards [continuous_fst.continuousAt.eventually_ne hu,
    fixed_order (f := fun q : PlanePair n => 2 * |inner ℝ q.1 q.2|) (g := fun q => ‖q.1‖^2)
      (by fun_prop) (by fun_prop) hs,
    fixed_order (f := fun q : PlanePair n => ‖q.1‖) (g := fun q => ‖q.2‖) (by fun_prop) (by fun_prop) hl,
    fixed_order ha continuous_const h₁,
    fixed_order ha (g := fun q => Y * ‖q.1‖^2) (by fun_prop) h₂] with q hq h₃ h₄ h₅ h₆
  constructor
  · rintro ⟨⟨h,hx,hy⟩,_⟩
    exact ⟨⟨hu,h₃.1.mp h.strip,h₄.1.mp h.length⟩,h₅.1.mp hx,lt_of_le_of_ne (h₆.2.mp hy) h₂⟩
  · rintro ⟨h,hx,hy⟩
    exact ⟨⟨⟨hq,h₃.1.mpr h.strip,h₄.1.mpr h.length⟩,h₅.1.mpr hx,h₆.2.mpr hy.le⟩,
      fun _ => ⟨hq,h₃.2.mpr h.strip,h₄.2.mpr h.length⟩⟩

theorem binaryCut_ae_continuous (hn : 2 ≤ n) (Y : ℝ) (strict : Bool) (w : PlanePair n → ℝ)
    (hw : ∀ p : PlanePair n, 0 < binaryArea p.1 p.2 → ContinuousAt w p) :
    ∀ᵐ p, ContinuousAt (binaryCut Y strict w) p := by
  filter_upwards [binaryRegular_ae hn Y] with p hp
  by_cases h : binaryDomain Y p
  · apply (hw p h.1.area_pos).congr
    filter_upwards [BinaryRegular.membership hp strict] with q hq
    exact (ite_eq_left (hq.mpr h)).symm
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [BinaryRegular.membership hp strict] with q hq
    exact (ite_eq_right (not_congr hq |>.mpr h)).symm

end
end Matrices
