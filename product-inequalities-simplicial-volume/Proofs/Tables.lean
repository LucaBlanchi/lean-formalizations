module

public import Proofs.Stair
public import Proofs.Gluing

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {p q n : ℕ}

def reindexRows (r : Fin p → Fin q) {k : ℕ} (u : Path p k n) : Path q k n :=
  fun i => (r (u i).1, (u i).2)

def reindexCols {k : ℕ} (r : Fin q → Fin k) (u : Path p q n) : Path p k n :=
  fun i => ((u i).1, r (u i).2)

def fresh (a : Fin p) (u : Path p q n) : Path p (q+1) (n+1) :=
  Fin.cons (a,0) (fun i => ((u i).1,(u i).2.succ))

@[simp] theorem fresh_head (a : Fin p) (u : Path p q n) : fresh a u 0 = (a,0) :=
  Fin.cons_zero _ _

@[simp] theorem fresh_tail (a : Fin p) (u : Path p q n) (i : Fin n) :
    fresh a u i.succ = ((u i).1, (u i).2.succ) := Fin.cons_succ _ _ _

theorem fresh_reindex (a : Fin p) (u : Path p q n) (r : Fin p → Fin p)
    (hr : r a = a) : fresh a (reindexRows r u) = reindexRows r (fresh a u) := by
  funext i
  cases i using Fin.cases <;> simp [reindexRows,hr]

theorem fresh_swap (a : Fin p) (u : Path p q n) (i j : Fin n) :
    fresh a (u ∘ swap i j) = fresh a u ∘ swap i.succ j.succ := by
  funext l
  cases l using Fin.cases with
  | zero =>
    rw [Function.comp_apply,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
      (Fin.succ_ne_zero _).symm,fresh_head,fresh_head]
  | succ l =>
    have e : swap i.succ j.succ l.succ = (swap i j l).succ := by
      by_cases h : l = i
      · subst l; simp
      by_cases h' : l = j
      · subst l; simp
      rw [swap_apply_of_ne_of_ne (by simpa using h) (by simpa using h'),
        swap_apply_of_ne_of_ne h h']
    simp [e]

theorem fresh_face (a : Fin p) (u : Path p q (n+1)) (i : Fin (n+1)) :
    fresh a (u ∘ i.succAbove) = fresh a u ∘ i.succ.succAbove := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Function.comp_apply,Fin.succAbove_of_castSucc_lt _ _ (by exact Nat.succ_pos i.val)]
    exact (fresh_head a _).trans (fresh_head a _).symm
  | succ j =>
    have e : i.succ.succAbove j.succ = (i.succAbove j).succ := by
      rcases lt_or_ge j.castSucc i with e|e
      · rw [Fin.succAbove_of_castSucc_lt _ _ e,Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Nat.succ_lt_succ e
      · rw [Fin.succAbove_of_le_castSucc _ _ e,Fin.succAbove_of_le_castSucc]
        · exact Nat.succ_le_succ e
    simp [e]

theorem fresh_columns (a : Fin p) (u : Path p q n) (i j : Fin q) :
    fresh a (reindexCols (swap i j) u) = reindexCols (swap i.succ j.succ) (fresh a u) := by
  funext l
  cases l using Fin.cases with
  | zero =>
    simp only [reindexCols,fresh_head]
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
  | succ l =>
    have e : swap i.succ j.succ (u l).2.succ = (swap i j (u l).2).succ := by
      by_cases h : (u l).2 = i
      · simp [h]
      by_cases h' : (u l).2 = j
      · simp [h']
      rw [swap_apply_of_ne_of_ne (by simpa using h) (by simpa using h'),
        swap_apply_of_ne_of_ne h h']
    simp [reindexCols,e]

/-- Pullbacks of alternating product cocycles evaluated on paired chains.
Row 2 is reserved as the anchor for extra vertical steps. -/
structure Table (F : Path (p+3) q n → ℝ) (T : ℝ) : Prop where
  bound : ∀ u, |F u| ≤ T
  skew : ∀ u, F (reindexRows (swap 0 1) u) = -F u
  perm : ∀ i j : Fin (p+3), i ≠ j → i ≠ 0 → j ≠ 0 → i ≠ 2 → j ≠ 2 →
    ∀ u, (∀ a, (u a).1 ≠ 0) → F (reindexRows (swap i j) u) = -F u
  col : ∀ i j : Fin q, i ≠ j → ∀ u, F (reindexCols (swap i j) u) = -F u
  absent : ∀ i : Fin q, ∀ u, (∀ a, (u a).2 ≠ i) → F u = 0
  alt : ∀ i j : Fin n, i ≠ j → ∀ u, F (u ∘ swap i j) = -F u
  closed : ∀ u : Path (p+3) q (n+1), (∑ i : Fin (n+1), (-1:ℝ)^i.val * F (u ∘ i.succAbove)) = 0

/-- Prepending a vertex from a fresh column preserves all hypotheses.
Its deletion contributes zero, so the cocycle identity descends literally. -/
theorem Table.step {F : Path (p+3) (q+1) (n+1) → ℝ} {T : ℝ}
    (h : Table F T) : Table (fun u => F (fresh 2 u)) T where
  bound _ := h.bound _
  skew u := by
    have e : swap (0 : Fin (p+3)) 1 2 = 2 :=
      swap_apply_of_ne_of_ne (fun h => absurd (congrArg Fin.val h) (show (2:ℕ) ≠ 0 by decide))
        (fun h => absurd (congrArg Fin.val h) (show (2:ℕ) ≠ 1 by decide))
    rw [fresh_reindex _ _ _ e,h.skew]
  perm i j hij hi hj hi' hj' u hu := by
    rw [fresh_reindex _ _ _ (swap_apply_of_ne_of_ne hi'.symm hj'.symm), h.perm _ _ hij hi hj hi' hj']
    intro a
    cases a using Fin.cases with
    | zero => rw [fresh_head]; exact show (2 : Fin (p+3)) ≠ 0 from by exact fun e => absurd (congrArg Fin.val e) (by exact Nat.noConfusion)
    | succ a => rw [fresh_tail]; exact hu _
  col i j ne u := by rw [fresh_columns,h.col _ _ (by simpa using ne)]
  absent i u hu := by
    apply h.absent i.succ
    intro a
    cases a using Fin.cases with
    | zero => rw [fresh_head]; exact (Fin.succ_ne_zero _).symm
    | succ a => rw [fresh_tail]; exact fun e => hu a (Fin.succ_injective _ e)
  alt i j hij u := by
    rw [fresh_swap,h.alt _ _ (by simpa using hij)]
  closed u := by
    have e := h.closed (fresh 2 u)
    have z : F (fresh 2 u ∘ (0 : Fin (n+2)).succAbove) = 0 := by
      apply h.absent 0
      intro i
      simp
    rw [Fin.sum_univ_succ,z,mul_zero,zero_add] at e
    simp only [← fresh_face, Fin.val_succ,pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,
      neg_eq_zero] at e
    exact e

end
end ProductVolume.Singular
