module

public import Proofs.Count
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace JSJLocal

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X R : Type*} [CommRing R]

/-- The coefficient lists of admissible fundamental cycles in a cover i.
Multiple occurrences and zeros are allowed. -/
abbrev Lists (X R : Type*) := X → (n : ℕ) → (Fin n → R) → Prop

def costs (N : R → ℝ) (F : Lists X R) (d : X → ℕ) (i : X) : Set ℝ :=
  {u | ∃ n a, F i n a ∧ u = (∑ j, N (a j)) / (d i : ℝ)}

def total (N : R → ℝ) (F : Lists X R) (d : X → ℕ) : Set ℝ :=
  ⋃ i, costs N F d i

noncomputable def intCost (m : ℤ) := |(m : ℝ)|

variable {N : RingSeminorm R} {F : Lists X R} {Z : Lists X ℤ} {d : X → ℕ}
    {v : ℝ}

theorem int_contracts (h : IsNonarchimedean N) (hn : N 1 = 1) (m : ℤ) :
    N (m : R) ≤ intCost m := by
  by_cases hm : m = 0
  · simp [hm, intCost]
  · have hb : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
    exact (integer_norm h hn m).trans (by unfold intCost; exact_mod_cast hb)

theorem approx (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hz : ∀ i n a, Z i n a → F i n (fun j => (a j : R)))
    (hi : IsGLB (total intCost Z d) v) (lo : v ∈ lowerBounds (total N F d)) :
    IsGLB (total N F d) v := by
  refine ⟨lo, ?_⟩
  intro u hu
  apply hi.2
  rintro _ hmem
  obtain ⟨i, n, a, ha, rfl⟩ := mem_iUnion.mp hmem
  refine le_trans (hu (mem_iUnion.mpr ⟨i, n, _, hz i n a ha, rfl⟩ : _ ∈ total N F d)) ?_
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j _ => int_contracts h hn _))
    (Nat.cast_nonneg _)

theorem zero_volume (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hz : ∀ i n a, Z i n a → F i n (fun j => (a j : R)))
    (hi : IsGLB (total intCost Z d) 0) : IsGLB (total N F d) 0 := by
  apply approx h hn hz hi
  intro u hu
  obtain ⟨i, n, a, ha, rfl⟩ := mem_iUnion.mp hu
  exact div_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) (Nat.cast_nonneg _)

theorem spherical (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hd : ∀ i, 0 < d i) (j : X) (hj : ∀ i, d i ≤ d j)
    (hs : F j 1 (fun _ => 1))
    (ho : ∀ i n a, F i n a → ∃ D : Fin n → ℤ, ∑ k, a k * (D k : R) = 1) :
    IsGLB (total N F d) (1 / (d j : ℝ)) := by
  constructor
  · intro u hu
    obtain ⟨i, n, a, ha, rfl⟩ := mem_iUnion.mp hu
    obtain ⟨D, hD⟩ := ho i n a ha
    obtain ⟨k, hk, hl, _⟩ := large_term h hn a _ D hD
    refine le_trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hd i))
      (Nat.cast_le.mpr (hj i))) ?_
    exact div_le_div_of_nonneg_right
      (hl.trans (Finset.single_le_sum (fun k _ => apply_nonneg N (a k)) hk)) (Nat.cast_nonneg _)
  · intro u hu
    exact hu (mem_iUnion.mpr ⟨j, 1, _, hs, by simp [hn]⟩)

theorem geometric {Y P V : Type*} [MeasurableSpace Y]
    [AddCommGroup V] [Module ℝ V]
    {μ : X → Measure Y} {v₃ : ℝ}
    (h : IsNonarchimedean N) (hn : N 1 = 1)
    (hd : ∀ i, 0 < d i) (hv : 0 < v₃)
    (hz : ∀ i n a, Z i n a → F i n (fun j => (a j : R)))
    (hi : IsGLB (total intCost Z d) v)
    (hm : ∀ i, μ i univ = ENNReal.ofReal (v₃ * (v * d i)))
    (hs : ∀ i n a, F i n a → ∃ (x : Fin n → P → Fin 4 → V), ∃ pieces U D,
      Straight (μ i) v₃ Finset.univ a x pieces U D) :
    IsGLB (total N F d) v := by
  apply approx h hn hz hi
  intro u hu
  obtain ⟨i, n, a, ha, rfl⟩ := mem_iUnion.mp hu
  obtain ⟨x, pieces, U, D, st⟩ := hs i n a ha
  have H := mass h hn st hv.le
  rw [hm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hv.le
    (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)), mul_le_mul_iff_right₀ hv] at H
  exact (le_div_iff₀ (Nat.cast_pos.mpr (hd i))).mpr H

theorem tower {u : X → ℝ} {S : X → Set ℝ} {f : ℕ → X}
    (h : IsGLB (⋃ i, S i) v) (hi : ∀ i, IsGLB (S i) (u i))
    (hc : ∀ i, ∃ n, u (f n) ≤ u i)
    (hm : Antitone (u ∘ f)) : Tendsto (u ∘ f) atTop (𝓝 v) := by
  apply tendsto_atTop_isGLB hm
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (hi (f n)).2 (fun _ hy => h.1 (mem_iUnion.mpr ⟨f n, hy⟩))
  · intro w hw
    apply h.2
    intro z hz
    obtain ⟨i, hi'⟩ := mem_iUnion.mp hz
    obtain ⟨n, hn⟩ := hc i
    exact (hw (mem_range_self n)).trans (hn.trans ((hi i).1 hi'))

end JSJLocal
