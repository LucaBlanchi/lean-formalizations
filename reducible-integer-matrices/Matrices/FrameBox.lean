module

public import Matrices.FrameLast
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


namespace Matrices.ReducedFrame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

/-- The final nonzero coefficient occurs without contributions from later
columns in the corresponding triangular coordinate. -/
theorem last_coordinate_bound (h : ReducedFrame v w u) (c : Fin n → ℤ) (j : Fin n)
    (hlast : ∀ i, j < i → c i = 0) :
    |(c j : ℝ)| * ‖w j‖ ≤ ‖∑ i, c i • v i‖ := by
  have hc := h.coordinate_bound c j
  rw [Finset.sum_eq_single j, h.diag j, mul_one] at hc
  · exact hc
  · intro i _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [h.lower j i hlt, mul_zero]
    · rw [hlast i hgt, Int.cast_zero, zero_mul]
  · simp

/-- Two lattice points of distance at most D agreeing modulo the coordinate
moduli must be identical. Compare the last unequal coefficient. -/
theorem eq_of_residues (h : ReducedFrame v w u) {D : ℝ}
    (c d : Fin n → ℤ) (hD : ‖(∑ i, d i • v i) - ∑ i, c i • v i‖ ≤ D)
    (he : ∀ i, (c i : ZMod (⌊D / ‖w i‖⌋₊ + 1)) = ↑(d i)) : c = d := by
  by_contra hne
  let s := Finset.univ.filter fun i => c i ≠ d i
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := s.max' hs
  have hj : c j ≠ d j := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hlast : ∀ i, j < i → d i - c i = 0 := by
    intro i hi
    apply sub_eq_zero.mpr
    by_contra hneq
    exact hi.not_ge (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hneq⟩))
  have hb := h.last_coordinate_bound (fun i => d i - c i) j hlast
  simp only [sub_smul, Finset.sum_sub_distrib] at hb
  have hupper := (le_div_iff₀ (norm_pos_iff.mpr (h.nz j))).mpr (hb.trans hD)
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (he j)
  have hlow : (↑(⌊D / ‖w j‖⌋₊ + 1) : ℤ) ≤ |d j - c j| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hj))) (by
      rcases le_or_gt 0 (d j - c j) with hl | hl
      · rwa [abs_of_nonneg hl]
      · rwa [abs_of_neg hl, dvd_neg])
  have hlowR := (Int.cast_le (R := ℝ)).mpr hlow
  rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_abs] at hlowR
  exact (Nat.lt_floor_add_one _).not_ge (hlowR.trans hupper)

/-- A finite collection of coefficient vectors whose lattice points lie in
a ball of radius R injects into a product of cyclic groups. -/
theorem card_ball (h : ReducedFrame v w u) {R : ℝ} (s : Finset (Fin n → ℤ))
    (hs : ∀ c ∈ s, ‖∑ i, c i • v i‖ ≤ R) :
    s.card ≤ ∏ i, (⌊2 * R / ‖w i‖⌋₊ + 1) := by
  classical
  let F : s → ((i : Fin n) → ZMod (⌊2 * R / ‖w i‖⌋₊ + 1)) := fun c i => ↑(c.val i)
  have hf : Function.Injective F := by
    intro c d hcd
    refine Subtype.ext (h.eq_of_residues (D := 2 * R) c.val d.val ?_ (fun i => congrFun hcd i))
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hs d.val d.property) (hs c.val c.property))
  simpa only [Fintype.card_coe, Fintype.card_pi, ZMod.card]
    using Fintype.card_le_of_injective F hf

end Matrices.ReducedFrame
