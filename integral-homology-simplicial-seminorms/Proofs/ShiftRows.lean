module

public import Proofs.ShiftPolar
public import Proofs.ShiftWindows
public import Proofs.WordLimit

@[expose] public section

namespace ZeroSeminorm.Polar

open Words Finset

abbrev Form := List ℕ × List ℕ

def evaluate {A : Type*} [AddCommGroup A] (g : ℕ → A) (v : Form) :=
  (v.1.map g).sum - (v.2.map g).sum

def weight (v : Form) (i : ℕ) : ℤ := (v.1.count i : ℤ) - v.2.count i

def inside (v : Form) (j : ℕ) := ∀ i ∈ v.1 ++ v.2, i ≤ j

instance (v : Form) (j : ℕ) : Decidable (inside v j) := by unfold inside;infer_instance

def decode (j : ℕ) : Form × ℕ := (Encodable.decode j.unpair.1).getD default

def row (j : ℕ) : Form :=
  if _ : inside (decode j).1 j then (decode j).1 else ([],[])

def tick (j : ℕ) := (decode j).2

def arrange (b : Form → ℕ → Fraction) (r : Form → ℕ → Bool) : Encoding.Data where
  R i := (b ([i],[]) 0).1 + 1
  u j i := weight (row j) i
  r j i := if r (row j) (tick j) then weight (row j) i else 0
  num j := (b (row j) (tick j)).1
  den j := (b (row j) (tick j)).2

theorem delayed (v : Form) (k : ℕ) : ∃ j, row j = v ∧ tick j = k := by
  let D := (v.1 ++ v.2).toFinset
  let s := D.sup id
  let j := Nat.pair (Encodable.encode (v,k)) s
  have E : decode j = (v,k) := by simp only [decode,j,Nat.unpair_pair,Encodable.encodek,Option.getD_some]
  have h : inside v j := by
    intro i hi
    have H : i ≤ s := Finset.le_sup (f:=id) (show i ∈ D from List.mem_toFinset.mpr hi)
    exact H.trans (Nat.right_le_pair _ _)
  exact ⟨j,by simp [row,E,h],by simp [tick,E]⟩

theorem within (j : ℕ) : inside (row j) j := by
  unfold row
  split
  · assumption
  · simp [inside]

theorem sum_count (l : List ℕ) (g : ℕ → ℝ) (j : ℕ) (h : ∀ i ∈ l, i ≤ j) :
    ∑ i ∈ range (j+1), (l.count i : ℝ) * g i = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have H := List.forall_mem_cons.mp h
    have ha : a ∈ range (j+1) := mem_range.mpr (by have := H.1;omega)
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,ha,
      ite_true,ih H.2,List.map_cons,List.sum_cons,add_comm]

theorem shifted (j : ℕ) (g : ℕ → ℝ) :
    Encoding.eval (fun j => weight (row j)) j g = evaluate g (row j) := by
  simp only [Encoding.eval,weight,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,
    evaluate]
  rw [sum_count _ g j (fun i h => within j i (List.mem_append.mpr (Or.inl h))),
    sum_count _ g j (fun i h => within j i (List.mem_append.mpr (Or.inr h)))]

theorem weight_eval (v : Form) (j : ℕ) (hv : row j = v) (g : ℕ → ℤ) :
    Encoding.dot (fun j => weight (row j)) j g = evaluate g v := by
  have H := shifted j (fun i => (g i:ℝ))
  rw [hv] at H
  apply Int.cast_injective (α:=ℝ)
  simp only [Encoding.dot,evaluate,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_list_sum,
    List.map_map,Function.comp_def]
  exact H

end ZeroSeminorm.Polar
