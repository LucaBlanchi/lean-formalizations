module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Matrices

open Polynomial

private theorem prod_distances_ge {R : ℝ} (hR : 0 < R) (x : ℂ)
    (s : Multiset ℂ) (h : ∀ z ∈ s, R ≤ ‖x - z‖) :
    R ^ s.card ≤ ‖(s.map (x - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h z (by simp)) (ih fun y hy => h y (by simp [hy]))
      (pow_nonneg hR.le _) (norm_nonneg _)

/-- §5. A monic polynomial of degree m whose absolute value is below R^m
has a complex root within distance R of the point of evaluation. -/
theorem exists_close_root_of_small_eval {m : ℕ} {R : ℝ} {P : ℂ[X]}
    (hP : P.Monic) (hm : P.natDegree = m) (hR : 0 < R)
    {x : ℂ} (hx : ‖P.eval x‖ < R ^ m) :
    ∃ z ∈ P.roots, ‖x - z‖ < R := by
  by_contra! h
  have hs := IsAlgClosed.splits P
  rw [hs.eval_eq_prod_roots_of_monic hP, ← hm, hs.natDegree_eq_card_roots] at hx
  exact hx.not_ge (prod_distances_ge hR x P.roots h)

private theorem mem_Icc_of_close {x : ℤ} {z : ℂ} {R : ℝ} (h : ‖(x : ℂ) - z‖ < R) :
    x ∈ Finset.Icc (⌊z.re⌋ - (⌈R⌉₊ : ℤ)) (⌊z.re⌋ + (⌈R⌉₊ : ℤ)) := by
  have h' := (Complex.abs_re_le_norm _).trans_lt h
  rw [Complex.sub_re, Complex.intCast_re, abs_lt] at h'
  have hu := Int.lt_floor_add_one z.re
  have hl := Int.floor_le z.re
  have hr := Nat.le_ceil R
  apply Finset.mem_Icc.mpr
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_sub, Int.cast_natCast]
    linarith
  · apply Int.lt_add_one_iff.mp
    apply (Int.cast_lt (R := ℝ)).mp
    rw [Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith

/-- Uniform in the integer sample set and all lower coefficients. -/
theorem card_small_eval {m : ℕ} {R : ℝ} {P : ℂ[X]} (hP : P.Monic)
    (hm : P.natDegree = m) (hR : 0 < R) (s : Finset ℤ) :
    (s.filter fun x : ℤ => ‖P.eval (x : ℂ)‖ < R ^ m).card ≤ m * (2 * ⌈R⌉₊ + 1) := by
  classical
  let nearRoot (z : ℂ) := Finset.Icc (⌊z.re⌋ - (⌈R⌉₊ : ℤ)) (⌊z.re⌋ + (⌈R⌉₊ : ℤ))
  have hc : (s.filter fun x : ℤ => ‖P.eval (x : ℂ)‖ < R ^ m) ⊆
      P.roots.toFinset.biUnion nearRoot := by
    intro x hx
    obtain ⟨z, hz, hdist⟩ := exists_close_root_of_small_eval hP hm hR (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr hz, mem_Icc_of_close hdist⟩
  calc
    _ ≤ (P.roots.toFinset.biUnion nearRoot).card := Finset.card_le_card hc
    _ ≤ ∑ z ∈ P.roots.toFinset, (nearRoot z).card := Finset.card_biUnion_le
    _ = ∑ _z ∈ P.roots.toFinset, (2 * ⌈R⌉₊ + 1) := by
      apply Finset.sum_congr rfl
      intro z _
      unfold nearRoot
      rw [Int.card_Icc]
      omega
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (P.roots.toFinset_card_le.trans (P.card_roots'.trans hm.le))

end Matrices
