module

public import Proofs.Trace
public import Proofs.EqLift

@[expose] public section
open Finset Equiv
namespace ProductVolume.Singular
noncomputable section
open Chain Rectangle

variable {p q n : ℕ} {T D : ℝ}

/-- The two apices are rows 0 and 1. A lower bound is retained for each
simplex obtainable by successive leaf removals in a half. -/
structure Pyramid (F : Path (p+3) (q+1) (n+1) → ℝ) (T D : ℝ) : Prop where
  bound : ∀ u, |F u| ≤ T
  skew : ∀ u, F (reindexRows (swap 0 1) u) = -F u
  base : ∀ (i j : Fin (p+1)), i ≠ j → ∀ u,
    F (reindexRows (swap i.succ.succ j.succ.succ) u) = -F u
  col : ∀ i j : Fin (q+1), i ≠ j → ∀ u, F (reindexCols (swap i j) u) = -F u
  absent : ∀ i : Fin (q+1), ∀ u, (∀ a, (u a).2 ≠ i) → F u = 0
  alt : ∀ i j : Fin (n+1), i ≠ j → ∀ u, F (u ∘ swap i j) = -F u
  closed : ∀ u : Path (p+3) (q+1) (n+2), (∑ i : Fin (n+2), (-1:ℝ)^i.val * F (u ∘ i.succAbove)) = 0
  lower : ∀ {s : ℝ} {u : Path (p+2) (q+1) (n+1)}, Cell u s →
    D ≤ s * F (reindexRows Fin.succ u)

def down (F : Path (p+3) (q+2) (n+2) → ℝ) (u : Path (p+3) (q+1) (n+1)) : ℝ :=
  (∑ i : Fin (p+1), F (fresh i.succ.succ u)) / (p+1 : ℝ)

theorem swap_twice (i j k : Fin (p+1)) :
    swap i.succ.succ j.succ.succ k.succ.succ = (swap i j k).succ.succ := by
  by_cases e : k = i
  · simp [e]
  by_cases e' : k = j
  · simp [e']
  rw [swap_apply_of_ne_of_ne (by simpa using e) (by simpa using e'),
    swap_apply_of_ne_of_ne e e']

theorem fresh_change {r : Fin p → Fin p} (a : Fin p) (u : Path p q n) :
    fresh (r a) (reindexRows r u) = reindexRows r (fresh a u) := by
  funext i
  cases i using Fin.cases <;> simp [reindexRows]

theorem fresh_succ (i : Fin p) (u : Path p q n) :
    fresh i.succ (reindexRows Fin.succ u) = reindexRows Fin.succ (fresh i u) := by
  funext j
  cases j using Fin.cases <;> simp [reindexRows]

/-- Attaching an extra column as a leaf at a uniformly averaged base point
preserves the estimate, with the sign of the vertical step. -/
theorem Pyramid.step {F : Path (p+3) (q+2) (n+2) → ℝ} (h : Pyramid F T D) :
    Pyramid (fun u => (-1:ℝ)^(p+1) * down F u) T D where
  bound u := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,down,abs_div,abs_of_pos (by positivity : 0 < (p+1:ℝ)),
      div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e : T * (p+1:ℝ) = ∑ _ : Fin (p+1), T := by simp [mul_comm]
    rw [e]
    exact sum_le_sum fun _ _ => h.bound _
  skew u := by
    have H (i : Fin (p+1)) : swap 0 1 i.succ.succ = i.succ.succ :=
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        change i.succ.succ ≠ (0 : Fin (p+2)).succ
        exact fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e))
    simp only [down,fun i => fresh_reindex _ u _ (H i),h.skew,sum_neg_distrib,neg_div,mul_neg]
  base i j ne u := by
    unfold down
    rw [←mul_neg,←neg_div,←sum_neg_distrib]
    apply congrArg (_ * ·)
    congr 1
    symm
    refine Fintype.sum_equiv (swap i j) _ _ ?_
    intro k
    rw [←swap_twice,fresh_change,h.base i j ne]
  col i j ne u := by
    simp only [down,fresh_columns,h.col _ _ (show i.succ ≠ j.succ by simpa using ne),
      sum_neg_distrib,neg_div,mul_neg]
  absent i u hu := by
    have e (k : Fin (p+1)) : F (fresh k.succ.succ u) = 0 := by
      refine h.absent i.succ _ ?_
      intro j
      cases j using Fin.cases with
      | zero => rw [fresh_head];exact (Fin.succ_ne_zero _).symm
      | succ j => rw [fresh_tail];exact fun H => hu _ (Fin.succ_injective _ H)
    simp [down,e]
  alt i j ne u := by
    simp only [down,fresh_swap,h.alt _ _ (show i.succ ≠ j.succ by simpa using ne),
      sum_neg_distrib,neg_div,mul_neg]
  closed u := by
    have e (k : Fin (p+1)) :
        ∑ i : Fin (n+2), (-1:ℝ)^i.val * F (fresh k.succ.succ (u ∘ i.succAbove)) = 0 := by
      have E := h.closed (fresh k.succ.succ u)
      have z : F (fresh k.succ.succ u ∘ (0 : Fin (n+3)).succAbove) = 0 := by
        apply h.absent 0
        intro i; simp
      rw [Fin.sum_univ_succ,z,mul_zero,zero_add] at E
      simp only [← fresh_face, Fin.val_succ,pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,
        neg_eq_zero] at E
      exact E
    unfold down
    simp only [div_eq_mul_inv,←mul_assoc]
    simp_rw [←sum_mul]
    simp only [mul_comm _ ((-1:ℝ)^(p+1)),mul_assoc]
    simp_rw [←mul_sum]
    simp_rw [mul_sum Finset.univ _ _]
    rw [sum_comm]
    simp_rw [←mul_sum,e];simp
  lower := by
    intro s u hu
    have E (k : Fin (p+1)) : D ≤ ((-1:ℝ)^(p+1)*s) * F
        (fresh k.succ.succ (reindexRows Fin.succ u)) := by
      rw [fresh_succ];exact h.lower (hu.col _)
    have H := sum_le_sum (s := Finset.univ) (fun k _ => E k)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,←mul_sum] at H
    rw [down,←mul_assoc,mul_comm s,←mul_div_assoc]
    exact (le_div_iff₀' (by positivity)).mpr H

end
end ProductVolume.Singular
