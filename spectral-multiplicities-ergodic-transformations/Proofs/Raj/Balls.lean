module
public import Proofs.Raj.SmallBall

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

variable {k N : ℕ}

def shear (a : Fin k → ℤ) := (∑ i, |(a i : ℝ)|) + 1

lemma shear_pos (a : Fin k → ℤ) : 0 < shear a := by unfold shear; positivity

lemma spread (a : Fin k → ℤ) (x y : Fin k → Torus) {d : ℝ} (hd : 0 ≤ d)
    (hx : ∀ i, dist (y i) (x i) ≤ d) :
    dist (combo a y) (combo a x) ≤ d * shear a := by
  simp only [combo,dist_eq_norm,← sum_sub_distrib, ← smul_sub]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ i, d * |(a i:ℝ)|)
  · apply sum_le_sum
    intro i _
    apply (norm_zsmul_le _ _).trans
    rw [mul_comm d,Int.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hx i) (by positivity)
  rw [← mul_sum,shear]
  gcongr; linarith

def patch (s : Fin N → Torus) (r : ℝ) := ⋃ i, closedBall (s i) (2*r)

def Clear (a : Fin k → ℤ) (t : Torus) (b : ℝ) (K : Set Torus) : Prop :=
  ∀ x : Fin k → Torus, (∀ i, x i ∈ K) →
    (∀ i j, i ≠ j → b ≤ dist (x i) (x j)) → combo a x ≠ t

lemma patch_clear (a : Fin k → ℤ) (t : Torus) {b r : ℝ} (hr : 0 < r)
    (hbr : 4*r < b) (s : Fin N → Torus)
    (hs : ∀ j : Fin k → Fin N, Injective j → 2*r*shear a < dist (combo a (s ∘ j)) t) :
    Clear a t b (patch s r) := by
  intro x hx hsep ht
  simp only [patch,Set.mem_iUnion,mem_closedBall] at hx
  choose j hj using hx
  have inj : Injective j := by
    intro i l eq
    by_contra ne
    have hu := hj i
    rw [eq] at hu
    linarith [hsep i l ne,dist_triangle_right (x i) (x l) (s (j l)),hj l]
  apply (hs j inj).not_ge
  rw [← ht,dist_comm]
  exact spread _ _ _ (by positivity) hj

lemma carries_patch (s : Fin N → Torus) (r : ℝ) :
    ∀ᵐ x ∂smooth s r, closedBall x r ⊆ patch s r := by
  filter_upwards [support_smooth s r] with x hx
  obtain ⟨i,hi⟩ := hx
  intro y hy
  exact Set.mem_iUnion.mpr ⟨i,mem_closedBall.mpr (by
    linarith [mem_closedBall.mp hy,dist_triangle y x (s i)])⟩

end SpectralMultiplicity.Raj
