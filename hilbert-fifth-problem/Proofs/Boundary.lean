module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
noncomputable section
namespace Gleason.Grid
open Finset Classical
abbrev V := ℕ → ℕ
abbrev A := Finset ℕ
abbrev R := ZMod 2
def shift (i t : ℕ) : V := fun j => if i = j then t else 0
@[simp] theorem sh0 (i : ℕ) : shift i 0 = 0 := by ext; simp [shift]
theorem shAdd (i t : ℕ) : shift i (t+1) = shift i t + shift i 1 := by
  ext j; by_cases h : i = j <;> simp [shift,h]

def B (f : A → V → R) (S : A) (x : V) :=
  ∑ i ∈ S, (f (S.erase i) x + f (S.erase i) (x + shift i 1))

theorem cycle (f : A → V → R) (S : A) (x : V) : B (B f) S x = 0 := by
  unfold B
  simp only [← sum_add_distrib]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.snd,p.fst⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    dsimp
    rw [erase_right_comm (s:=S) (a:=i) (b:=j), add_right_comm x (shift i 1),
      ← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_mod_two]
    rw [add_add_add_comm]
  · rintro ⟨i,j⟩ h _ e
    exact (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    obtain ⟨a,b⟩ := mem_sigma.mp h
    obtain ⟨t,z⟩ := mem_erase.mp b
    exact mem_sigma.mpr ⟨z,mem_erase.mpr ⟨Ne.symm t,a⟩⟩
  · intros; rfl

def Cell (S : A) (x y : V) := ∀ j, if j ∈ S then x j ≤ y j ∧ y j ≤ x j + 1 else y j = x j

def paint (c : V → ℕ) : ℕ → A → V → R
  | 0,_,x => if c x = 0 then 1 else 0
  | k+1,S,x => if ∀ y, Cell S x y → c y ≤ k+1 then B (paint c k) S x else 0

theorem subcell {S : A} {x y : V} {i t : ℕ} (hi : i ∈ S) (ht : t ≤ 1)
    (hy : Cell (S.erase i) (x + shift i t) y) : Cell S x y := by
  intro j
  specialize hy j
  by_cases e : i = j
  · subst j; simp [shift,hi] at hy ⊢;omega
  · simpa [shift,e,Ne.symm e] using hy

theorem face {S : A} {x : V} {f : A → V → R} (h : B f S x ≠ 0) :
    ∃ i ∈ S, ∃ t ≤ 1, f (S.erase i) (x + shift i t) ≠ 0 := by
  by_contra! p
  apply h
  apply sum_eq_zero
  intro i hi
  simpa using congrArg₂ (·+·) (p i hi 0 (by decide)) (p i hi 1 le_rfl)

theorem bright {c : V → ℕ} {S : A} {x : V} {k : ℕ} (h : paint c k S x ≠ 0) :
    ∀ i ≤ k, ∃ y, Cell S x y ∧ c y = i := by
  induction k generalizing S x with
  | zero =>
    simp [paint] at h
    intro i hi
    exact ⟨x,by intro j;split <;> simp,by omega⟩
  | succ k ih =>
    rw [paint] at h
    split at h
    next top =>
      intro i hi
      by_cases e : i ≤ k
      · obtain ⟨j,hj,t,ht,b⟩ := face h
        obtain ⟨y,hy,z⟩ := ih b i e
        exact ⟨y,subcell hj ht hy,z⟩
      by_contra! miss
      have m (y) (hy : Cell S x y) : c y ≤ k := by
        have := top y hy;have := miss y hy;omega
      cases k with
      | zero =>
        apply h; apply sum_eq_zero;intro j hj
        have a := m x (by intro j;split <;> simp)
        have b := m _ (subcell (x:=x) hj le_rfl
          (show Cell (S.erase j) (x+shift j 1) (x+shift j 1) by intro i;split <;> simp))
        simp [paint,Nat.eq_zero_of_le_zero a,Nat.eq_zero_of_le_zero b,show (1:R)+1=0 by decide]
      | succ k =>
        apply h
        rw [← cycle (paint c k) S x]
        apply sum_congr rfl
        intro j hj
        have a : ∀ y, Cell (S.erase j) x y → c y ≤ k+1 := fun y hy =>
          m y (subcell hj (t:=0) (by decide) (by simpa using hy))
        have b : ∀ y, Cell (S.erase j) (x+shift j 1) y → c y ≤ k+1 :=
          fun y hy => m y (subcell hj le_rfl hy)
        rw [paint,paint,ite_eq_left a,ite_eq_left b]
    next => contradiction
end Gleason.Grid
