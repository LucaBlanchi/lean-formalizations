module

public import Proofs.Gains.Bridge
public import Proofs.Factors
import Mathlib.Tactic.FinCases

/-! The eight terms of each factor. Arbitrary choices in different
blocks multiply independently. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

abbrev Pattern := Finset (Fin 4)

def patterns : Finset Pattern :=
  {∅,{0},{1},{2},{3},{0,1},{1,2},{0,3}}

def part (i : ℕ) (A : Label) : Pattern := univ.filter fun j => (i,j) ∈ A

def line (i : ℕ) (S : Pattern) : Label := S.image fun j => (i,j)

def all (I : Finset ℕ) := (axes I).powerset.filter fun A => ∀ i ∈ I, part i A ∈ patterns

def pairBit (S : Pattern) : ℕ := if S.card = 2 then 1 else 0
def bonus (I : Finset ℕ) (A : Label) := ∑ i ∈ I, pairBit (part i A)

variable {u v w : Coord} {I : Finset ℕ} {S : Pattern} {A : Label} {i j : ℕ}

@[simp] lemma mem_part {k : Fin 4} : k ∈ part i A ↔ (i,k) ∈ A := by simp [part]

@[simp] lemma mem_line : u ∈ line i S ↔ u.1 = i ∧ u.2 ∈ S := by
  rcases u with ⟨j,k⟩
  simp [line,eq_comm,and_comm]

lemma mem_all : A ∈ all I ↔ A ⊆ axes I ∧ ∀ i ∈ I, part i A ∈ patterns := by
  simp only [all,mem_filter,mem_powerset]

lemma part_single (u : Coord) (i : ℕ) :
    part i {u} = if u.1 = i then {u.2} else ∅ := by
  rcases u with ⟨j,k⟩
  ext l
  simp [eq_comm]
  split <;> simp_all [eq_comm]

lemma part_insert (u : Coord) (A : Label) (i : ℕ) :
    part i (insert u A) = if u.1 = i then insert u.2 (part i A) else part i A := by
  rcases u with ⟨j,k⟩
  ext l
  simp
  split <;> simp_all [eq_comm]

@[simp] lemma part_empty (i : ℕ) : part i ∅ = ∅ := by ext;simp

@[simp] lemma zero_pattern : ∅ ∈ patterns := by decide
@[simp] lemma one_pattern (j : Fin 4) : {j} ∈ patterns := by fin_cases j <;> decide

lemma pair_pattern {i j : Fin 4} (h : Adj i j) : {i,j} ∈ patterns := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

lemma valid_pattern : ∀ S ∈ patterns, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Adj i j := by
  intro S h
  simp only [patterns,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Adj <;> decide

lemma zero_label (I : Finset ℕ) : ∅ ∈ all I := mem_all.mpr ⟨empty_subset _,by simp⟩

lemma one_label (h : u ∈ axes I) : {u} ∈ all I := by
  refine mem_all.mpr ⟨singleton_subset_iff.mpr h,fun i _ => ?_⟩
  rw [part_single]
  split <;> simp

lemma pair_label (h : u ∈ axes I) (k : v ∈ axes I) (d : Compatible u v) : {u,v} ∈ all I := by
  refine mem_all.mpr ⟨insert_subset h (singleton_subset_iff.mpr k),fun i _ => ?_⟩
  rw [part_insert,part_single]
  split_ifs with a t <;> first | simp | skip
  exact pair_pattern (d.resolve_left (not_not.mpr (a.trans t.symm)))

lemma triple_label (h : u ∈ axes I) (k : v ∈ axes I) (l : w ∈ axes I)
    (d : u.1 ≠ v.1) (f : v.1 ≠ w.1) (g : u.1 ≠ w.1) : {u,v,w} ∈ all I := by
  refine mem_all.mpr ⟨insert_subset h (insert_subset k (singleton_subset_iff.mpr l)),fun i _ => ?_⟩
  rw [part_insert,part_insert,part_single]
  split_ifs <;> first | omega | simp

lemma label_valid (a : A ∈ all I) (h : u ∈ A) (k : v ∈ A) (d : u ≠ v) : Compatible u v := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  by_cases e : i = j
  · subst j
    have hm := mem_axes.mp ((mem_all.mp a).1 h)
    exact Or.inr (valid_pattern _ ((mem_all.mp a).2 _ hm) _ (mem_part.mpr h) _ (mem_part.mpr k)
      (by intro eq;exact d (by rw [eq])))
  exact Or.inl e

@[simp] lemma pairBit_empty : pairBit ∅ = 0 := by simp [pairBit]
@[simp] lemma pairBit_single (i : Fin 4) : pairBit {i} = 0 := by simp [pairBit]
@[simp] lemma bonus_empty (I : Finset ℕ) : bonus I ∅ = 0 := by simp [bonus]

lemma bonus_single (I : Finset ℕ) (u : Coord) : bonus I {u} = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [part_single]
  split <;> simp

lemma bonus_link (h : u ∈ axes I) (d : u.1 = v.1) (l : Adj u.2 v.2) : bonus I {u,v} = 1 := by
  have ne : u.2 ≠ v.2 := by unfold Adj at l;omega
  rw [bonus,sum_eq_single_of_mem u.1 (mem_axes.mp h)]
  · simp [part_insert,part_single,pairBit,d,ne]
  intro i _ k
  rw [part_insert,part_single,ite_eq_right (Ne.symm k),ite_eq_right (by omega)]
  simp

lemma bonus_bound (I : Finset ℕ) (A : Label) : bonus I A ≤ I.card := by
  simpa [bonus] using sum_le_sum (s:=I) (f:=fun i => pairBit (part i A)) (g:=fun _ => 1)
    (fun _ _ => by unfold pairBit;split <;> decide)

end ChainLengths.Gains
