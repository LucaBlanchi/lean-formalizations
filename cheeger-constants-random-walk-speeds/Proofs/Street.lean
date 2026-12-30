module

public import Proofs.Words
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.OfFn

@[expose] public noncomputable section

namespace Cheeger.Speed.Street
open Multiplicative Finset Classical

abbrev Color := ZMod 16
abbrev P := Multiplicative Color ≀ᵣ Multiplicative ℤ
abbrev Letter := Option (Bool × Color)

def ht (p : P) := toAdd p.right
def tag (p : P) (i : ℤ) := toAdd (p.left (ofAdd i))
def hop (a : Color) : P := ⟨fun i => ofAdd (if toAdd i = 0 then a else 0),ofAdd 1⟩
def move : Letter → P
  | none => 1
  | some (true,a) => hop a
  | some (false,a) => (hop a)⁻¹

def flip : Letter → Letter
  | none => none
  | some (b,a) => some (!b,a)

def key (w : List Color) : P := val hop w

@[simp] lemma ht_one : ht 1 = 0 := rfl
@[simp] lemma tag_one (i) : tag 1 i = 0 := rfl
@[simp] lemma ht_hop (a : Color) : ht (hop a) = 1 := rfl
@[simp] lemma ht_mul (p q : P) : ht (p*q) = ht p + ht q := rfl
@[simp] lemma ht_inv (p : P) : ht p⁻¹ = -ht p := rfl
lemma tag_mul (p q : P) (i : ℤ) : tag (p*q) i = tag p i + tag q (i-ht p) := by
  change _ = _ + toAdd (q.left (ofAdd (i-ht p)))
  rw [sub_eq_neg_add,ofAdd_add]
  rfl
lemma tag_hop (a : Color) (i : ℤ) : tag (hop a) i = if i = 0 then a else 0 := rfl

@[simp] lemma move_flip (a) : move (flip a) = (move a)⁻¹ := by
  rcases a with _|⟨(_|_),a⟩ <;> simp [move,flip]
@[simp] lemma flip_flip (a) : flip (flip a) = a := by
  rcases a with _|⟨(_|_),a⟩ <;> rfl

lemma hop_inj : Function.Injective hop := by
  intro a b h
  simpa [tag_hop] using congrArg (fun p => tag p 0) h

lemma move_inj : Function.Injective move := by
  rintro (_|⟨(_|_),a⟩) (_|⟨(_|_),b⟩) h <;> have t := congrArg ht h <;>
    simp [move] at t h ⊢ <;> exact hop_inj h

@[simp] lemma ht_key (w) : ht (key w) = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change ht (hop i * key w) = _
    simp [ih,add_comm]

lemma tag_key (w : List Color) (i : ℕ) (h : i < w.length) : tag (key w) i = w[i] := by
  have neg (v : List Color) (j : ℤ) (hj : j < 0) : tag (key v) j = 0 := by
    induction v generalizing j with
    | nil => rfl
    | cons a v ih =>
      change tag (hop a * key v) j = _
      rw [tag_mul,tag_hop,ite_eq_right hj.ne,ht_hop,ih _ (by omega),zero_add]
  induction w generalizing i with
  | nil => simp at h
  | cons a w ih =>
    change tag (hop a * key w) i = _
    rw [tag_mul,tag_hop,ht_hop]
    cases i with
    | zero => simp [neg w (-1) (by decide)]
    | succ i =>
      simp only [List.length_cons] at h
      simpa [show (i:ℤ)+1 ≠ 0 by omega] using ih i (by omega)

lemma key_inj : Function.Injective key := by
  intro v w e
  have l : v.length = w.length := by simpa using congrArg ht e
  apply List.ext_getElem l
  intro i hi hj
  rw [← tag_key _ i hi,← tag_key _ i hj,e]

def hit (h : ℤ) (w : List Color) (p : P) : Letter → ℕ
  | none => 0
  | some (true,a) => if a = tag (key w) (ht p - h) then 1 else 0
  | some (false,a) => if a = tag (key w) (ht p - 1 - h) then 1 else 0

def count (h : ℤ) (w : List Color) : P → List Letter → ℕ
  | _, [] => 0
  | p, a::u => hit h w p a + count h w (p*move a) u

lemma hit_le (h w p a) : hit h w p a ≤ 1 := by
  rcases a with _|⟨(_|_),a⟩ <;> simp [hit] <;> split <;> decide

lemma count_le (h w p u) : count h w p u ≤ u.length := by
  induction u generalizing p with
  | nil => exact le_rfl
  | cons a u ih =>
    rw [count,List.length_cons]
    have := ih (p*move a)
    have := hit_le h w p a
    omega

lemma count_append (h w p u v) :
    count h w p (u++v) = count h w p u + count h w (p * val move u) v := by
  induction u generalizing p with
  | nil => simp [count]
  | cons a u ih => simp only [List.cons_append,count,ih,val_cons,mul_assoc,add_assoc]

lemma count_avg (h w p) (z : ℝ) :
    (Trial.uniform Letter).avg (fun a => z ^ hit h w p a) = 1+2*(z-1)/33 := by
  have eq (b : Bool) (a : Color) :
      z^hit h w p (some (b,a)) =
        1 + if a = tag (key w) ((if b then ht p else ht p-1)-h) then z-1 else 0 := by
    cases b <;> simp [hit] <;> split <;> simp
  rw [Trial.avg_uniform,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [eq,sum_add_distrib]
  simp [hit,Color,Letter,ZMod.card]
  ring

lemma count_mgf (h w p n) (z : ℝ) :
    (words Letter n).avg (fun u => z ^ count h w p u) = (1+2*(z-1)/33)^n := by
  induction n generalizing p with
  | zero => simp [words,count]
  | succ n ih =>
    rw [Trial.runs_succ]
    simp only [count,pow_add,Trial.avg_mul,show ∀ p,
      ((Trial.uniform Letter).runs n).avg (fun u => z^count h w p u) = _ from ih,
      Trial.avg_mul',count_avg,pow_succ']

end Cheeger.Speed.Street
