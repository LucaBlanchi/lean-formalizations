module

public import Proofs.Gains.Paths
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The distance along any path is bounded by the doubling clock.
Use a common power of two to turn the full expansion into integers. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

variable {B i j e f k m s n : ℕ} {a : Trace B} {z y : Mask}

def dist (a : Trace B) (z : Mask) : ℕ := ∑ e ∈ z, a.q e
def src (a : Trace B) (e : ℕ) := a.t (e+1)-a.q e
def dst (a : Trace B) (e : ℕ) := a.t (e+1)

lemma Walk.clock (w : Walk a i z) : dist a z ≤ a.t i := by
  induction w with
  | start => simp [dist]
  | left b _ ih =>
    have g := a.gate _ b
    exact ih.trans (a.mono (g.left.trans (Nat.le_succ _)) b)
  | @right i z b w ih =>
    have g := a.gate _ b
    unfold dist at *
    rw [sum_insert (w.avoid g.right),add_comm]
    exact (Nat.add_le_add_right ih _).trans g.lo

lemma Walk.ordered (w : Walk a i z) (u : e ∈ z) (v : f ∈ z) (l : e < f) :
    dst a e ≤ src a f := by
  induction w with
  | start => simp at u
  | left _ _ ih => exact ih u v
  | @right i z b w ih =>
    have g := a.gate _ b
    have e' : e ∈ z := (mem_insert.mp u).resolve_left (by
      have := (Walk.right b w).lt v
      omega)
    rcases mem_insert.mp v with rfl|v'
    · unfold dst src
      exact (a.mono (w.lt e') w.le).trans (Nat.le_sub_of_add_le g.lo)
    exact ih e' v'

lemma expansion (a : Trace B) (h : i ≤ B) :
    a.x i = ∑ z ∈ paths a i, 1/(2:ℝ)^dist a z := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [a.start,paths_zero,dist]
    | succ i =>
      have g := a.gate _ h
      rw [g.sum,paths_step h,sum_union (paths_disjoint h a),sum_image (insert_inj h a),
        ih _ (Nat.lt_succ_of_le g.left) (g.left.trans (Nat.le_of_succ_le h)),ih _ (Nat.lt_succ_of_le g.right) (g.right.trans (Nat.le_of_succ_le h)),
        Finset.sum_div]
      congr 1
      refine sum_congr rfl fun z hz => ?_
      unfold dist
      rw [sum_insert ((mem_paths.mp hz).avoid g.right),pow_add,div_div,mul_comm]

def exponent (a : Trace B) (m j : ℕ) (z : Mask) := m+j+a.t B - dist a z

lemma path_sum (h : Ends a m j n) :
    ∑ z ∈ paths a B, 2^exponent a m j z = n * 2^(B+a.t B) := by
  have u : ∑ z ∈ paths a B, (2:ℝ)^exponent a m j z = (n:ℝ)*2^(B+a.t B) := by
    calc
      _ = (∑ z ∈ paths a B, 1/(2:ℝ)^dist a z)*2^(m+j+a.t B) := by
        rw [sum_mul]
        refine sum_congr rfl fun z hz => ?_
        have l := (mem_paths.mp hz).clock
        unfold exponent
        rw [one_div,inv_mul_eq_div,eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel (by omega)]
      _ = _ := by
        rw [←expansion a le_rfl,pow_add,pow_add _ B,←mul_assoc,
          show a.x B * 2^(m+j) = (n:ℝ)*2^B from h,mul_assoc]
  exact_mod_cast u

end ChainLengths.Gains
