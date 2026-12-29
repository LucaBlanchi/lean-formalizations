module
public import Proofs.Boundary
@[expose] public section
noncomputable section
namespace Gleason.Grid
open Finset Classical
variable {N k n i : ℕ} {S : A} {x : V}

def total (N : ℕ) (S : A) (f : V → R) : ℕ → V → R
  | 0,x => f x
  | n+1,x => if n ∈ S then ∑ j ∈ range N, total N S f n (x+shift n j) else total N S f n x

theorem distribute (N : ℕ) (S : A) (f : ℕ → V → R) (n : ℕ) (x : V) :
    total N S (fun y => ∑ i ∈ S, f i y) n x = ∑ i ∈ S, total N S (f i) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : n ∈ S
    · simp only [total,h,↓reduceIte,ih]; rw [sum_comm]
    · simp only [total,h,↓reduceIte,ih]

theorem pair (N : ℕ) (S : A) (f : V → R) (n : ℕ) (x z : V) :
    total N S (fun y => f y + f (y+z)) n x =
      total N S f n x + total N S f n (x+z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : n ∈ S
    · simp only [total,h,↓reduceIte,ih,sum_add_distrib,add_right_comm x z]
    · simp only [total,h,↓reduceIte,ih]

theorem restrict (N : ℕ) (S : A) (f : V → R) (n : ℕ) (x : V) (b : n ≤ i) :
    total N (S.erase i) f n x = total N S f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [total,mem_erase,ne_eq,show n ≠ i by omega,not_false_eq_true,true_and,ih _ (by omega)]

theorem telescope (N : ℕ) (hi : i ∈ S) (f : V → R) (n : ℕ) (x : V) (b : i < n) :
    total N S (fun y => f y + f (y+shift i 1)) n x =
      total N (S.erase i) f n x + total N (S.erase i) f n (x+shift i N) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases e : n = i
    · subst n
      simp only [total,hi,↓reduceIte,notMem_erase,pair,restrict N S f i _ le_rfl]
      have q := sum_range_sub' (fun j => total N S f i (x+shift i j)) N
      simp only [sh0,add_zero,sub_eq_add_neg,ZMod.neg_eq_self_mod_two] at q
      rw [← q]
      exact sum_congr rfl fun j _ => by rw [shAdd i j,add_assoc]
    by_cases h : n ∈ S
    · simp only [total,mem_erase,e,ne_eq,not_false_eq_true,h,and_self,↓reduceIte,
        ih _ (by omega),sum_add_distrib,add_right_comm x (shift i N)]
    · simp [total,h,ih _ (by omega)]

theorem stokes (N : ℕ) (f : A → V → R) (hs : S ⊆ range n) :
    total N S (B f S) n x = ∑ i ∈ S, (total N (S.erase i) (f (S.erase i)) n x +
      total N (S.erase i) (f (S.erase i)) n (x+shift i N)) := by
  unfold B
  rw [distribute N S (fun i y => f (S.erase i) y + f (S.erase i) (y+shift i 1))]
  exact sum_congr rfl fun i hi => telescope N hi _ n _ (mem_range.mp (hs hi))

def Base (N n : ℕ) (S : A) (x y : V) :=
  ∀ j, if j ∈ S ∧ j < n then x j ≤ y j ∧ y j < x j + N else y j = x j

theorem blast (f : V → R) (h : ∀ y, Base N n S x y → f y = 0) : total N S f n x = 0 := by
  induction n generalizing x with
  | zero => exact h x (by simp [Base])
  | succ n ih =>
    rw [total]
    split
    next t =>
      apply sum_eq_zero
      intro i hi
      apply ih
      intro y hy
      apply h
      intro j
      specialize hy j
      by_cases e : n = j
      · subst j; have := mem_range.mp hi; simp [shift,t] at *;omega
      · simp only [Pi.add_apply,shift,e,↓reduceIte,add_zero] at hy
        simpa only [show j < n+1 ↔ j < n by omega] using hy
    next t =>
      apply ih
      intro y hy
      apply h
      intro j
      by_cases e : n = j
      · subst j;simpa [t] using hy n
      · simpa only [show j < n+1 ↔ j < n by omega] using hy j

theorem agree (f g : V → R) (h : ∀ y, Base N n S x y → f y = g y) : total N S f n x = total N S g n x := by
  induction n generalizing x with
  | zero => exact h x (by simp [Base])
  | succ n ih =>
    rw [total,total]
    split
    next t =>
      apply sum_congr rfl
      intro i hi
      apply ih
      intro y hy
      apply h
      intro j
      specialize hy j
      by_cases e : n = j
      · subst j; have := mem_range.mp hi; simp [shift,t] at *;omega
      · simp only [Pi.add_apply,shift,e,↓reduceIte,add_zero] at hy
        simpa only [show j < n+1 ↔ j < n by omega] using hy
    next t =>
      apply ih
      intro y hy
      apply h
      intro j
      by_cases e : n = j
      · subst j;simpa [t] using hy n
      · simpa only [show j < n+1 ↔ j < n by omega] using hy j

theorem upto (f : V → R) (b : S ⊆ range k) (t : k ≤ n) :
    total N S f n x = total N S f k x := by
  induction n,t using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h : n ∉ S := fun h => (mem_range.mp (b h)).not_ge hn
    simp [total,h,ih]
end Gleason.Grid
