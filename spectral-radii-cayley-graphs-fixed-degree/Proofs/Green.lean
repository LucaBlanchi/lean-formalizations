module
public import Proofs.Inverse
public import Proofs.Scales
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
open Real Set
namespace SpectralRadii

abbrev Bits := ℕ → Bool
noncomputable def green (a : Bits → ℕ → ℝ) (x : Bits) (t : ℝ) :=
  ∑' n : ℕ, a x n * t^n

structure Walks (a : Bits → ℕ → ℝ) : Prop where
  empty : ∀ x, a x 0 = 1
  nonneg : ∀ x n, 0 ≤ a x n
  bound : ∀ x n, a x n ≤ 65^n
  cont : ∀ n, Continuous (fun x => a x n)
  mono : ∀ x y, x ≤ y → ∀ n, a x n ≤ a y n

namespace Walks
variable {a : Bits → ℕ → ℝ} (h : Walks a)
include h

theorem term_bound (x : Bits) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    a x n * t^n ≤ (1/2 : ℝ)^n := by
  calc
    _ ≤ 65^n * t^n := mul_le_mul_of_nonneg_right (h.bound x n) (pow_nonneg ht.1 _)
    _ = (65*t)^n := by rw [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) ht.1) (by linarith [ht.2]) _

theorem summable (x : Bits) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    Summable (fun n => a x n * t^n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (h.nonneg x n) (pow_nonneg ht.1 n))
    (fun n => h.term_bound x n ht) (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem bounds (x : Bits) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    1 ≤ green a x t ∧ green a x t ≤ 2 := by
  constructor
  · have H := (h.summable x ht).le_tsum 0 fun n _ => mul_nonneg (h.nonneg x n) (pow_nonneg ht.1 n)
    simpa [green,h.empty] using H
  · have H := (h.summable x ht).tsum_le_tsum (fun n => h.term_bound x n ht)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at H
    norm_num [green] at H ⊢
    exact H

theorem joint {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1/1000) :
    Continuous (fun p : Bits × Icc l u => green a p.1 p.2) := by
  apply continuous_tsum (f := fun n (p : Bits × Icc l u) => a p.1 n * (p.2.val)^n)
    (fun n => ((h.cont n).comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_snd).pow n))
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  intro n p
  have hp := hl.trans p.2.property.1
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg _ _) (pow_nonneg hp _))]
  exact h.term_bound _ _ ⟨hp,p.2.property.2.trans hu⟩

theorem increasing (x : Bits) {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1/1000) :
    StrictMono (fun t : Icc l u => t.val * green a x t) := by
  intro t s hts
  have ht : t.val ∈ Icc (0:ℝ) (1/1000) := ⟨hl.trans t.property.1,t.property.2.trans hu⟩
  have hs : s.val ∈ Icc (0:ℝ) (1/1000) := ⟨hl.trans s.property.1,s.property.2.trans hu⟩
  have H : green a x t ≤ green a x s :=
    (h.summable x ht).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.1 (show t.val ≤ s.val from le_of_lt hts) n) (h.nonneg _ _))
        (h.summable x hs)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (show t.val < s.val from hts)
    (lt_of_lt_of_le zero_lt_one (h.bounds x ht).1)) (mul_le_mul_of_nonneg_left H hs.1)

theorem solve (x : Bits) {l u w : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1/1000)
    (hw : w ∈ Icc (2*l) u) : ∃ t : Icc l u, t.val * green a x t = w := by
  have hlu : l ≤ u := by linarith [hw.1,hw.2]
  have hc : ContinuousOn (fun t => t * green a x t) (Icc l u) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.mul ((h.joint hl hu).comp (continuous_const.prodMk continuous_id))
  have b := h.bounds x (show l ∈ Icc (0:ℝ) (1/1000) from ⟨hl,hlu.trans hu⟩)
  have c := h.bounds x (show u ∈ Icc (0:ℝ) (1/1000) from ⟨hl.trans hlu,hu⟩)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hlu hc
    (show w ∈ Icc (l * green a x l) (u * green a x u) from
      ⟨by nlinarith [b.2,hw.1],by nlinarith [c.1,hw.2]⟩)
  exact ⟨⟨t,ht⟩,he⟩
end Walks
end SpectralRadii
