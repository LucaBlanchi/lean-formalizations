module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DenseSpectrum

open FreeGroup

variable {X : Type*}

abbrev Letters (X : Type*) := List (X × Bool)

theorem cancellation (u v : Letters X) (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    ∃ a b c, u = a ++ b ∧ v = invRev b ++ c ∧ FreeGroup.IsReduced (a ++ c) := by
  induction u using List.reverseRec generalizing v with
  | nil => exact ⟨[],[],v,rfl,rfl,hv⟩
  | append_singleton u p ih =>
    cases v with
    | nil => exact ⟨u ++ [p],[],[],by simp,rfl,by simpa using hu⟩
    | cons q v =>
      by_cases h : p.1 = q.1 → p.2 = q.2
      · refine ⟨u ++ [p],[],q :: v,by simp,rfl,?_⟩
        rw [List.append_assoc,List.singleton_append]
        exact List.isChain_append_cons_cons.mpr ⟨hu,h,hv⟩
      have he : invRev [p] = [q] := by
        obtain ⟨x,b⟩ := p
        obtain ⟨y,c⟩ := q
        simp at h
        obtain ⟨rfl,h⟩ := h
        cases b <;> cases c <;> first | rfl | exact False.elim (h rfl)
      obtain ⟨a,b,c,h₁,h₂,h₃⟩ := ih v hu.left_of_append hv.tail
      exact ⟨a,b ++ [p],c,by rw [h₁,List.append_assoc],by rw [invRev_append,he,h₂];simp,h₃⟩

def contribution (H : X → X → ℝ) (x y : X × Bool) :=
  if x.2 && !y.2 then H x.1 y.1 else 0

def weight (H : X → X → ℝ) : Letters X → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: u => contribution H x y + weight H (y :: u)

variable {H : X → X → ℝ} {M : ℝ}

theorem weight_last (H : X → X → ℝ) (x y : X × Bool) (u : Letters X) :
    weight H (u ++ [x,y]) = weight H (u ++ [x]) + contribution H x y := by
  induction u with
  | nil => simp [weight]
  | cons a u ih =>
    cases u with
    | nil => simp [weight]
    | cons b u => simp only [List.cons_append, weight] at *; rw [ih,add_assoc]

theorem weight_neg (ha : ∀ x y, H y x = -H x y) (u : Letters X) :
    weight H (invRev u) = -weight H u := by
  induction u with
  | nil => simp [invRev,weight]
  | cons a u ih =>
    cases u with
    | nil => simp [invRev,weight]
    | cons b u =>
      rw [invRev_cons, invRev_cons, List.append_assoc]
      rw [invRev_cons] at ih
      change weight H (invRev u ++ [(b.1,!b.2),(a.1,!a.2)]) = _
      rw [weight_last, show weight H (invRev u ++ [(b.1,!b.2)]) = _ from ih, weight]
      have he : contribution H (b.1,!b.2) (a.1,!a.2) = -contribution H a b := by
        obtain ⟨x,s⟩ := a
        obtain ⟨y,t⟩ := b
        cases s <;> cases t <;> simp [contribution,ha x y]
      rw [he]; ring

theorem weight_append (hp : 0 ≤ M) (hb : ∀ x y, |H x y| ≤ M) (u v : Letters X) :
    |weight H (u ++ v) - weight H u - weight H v| ≤ M := by
  induction u with
  | nil => simpa [weight] using hp
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simpa [weight] using hp
      | cons b v =>
        simp only [List.singleton_append,weight,sub_zero,add_sub_cancel_right]
        unfold contribution
        split
        · exact hb _ _
        · rwa [abs_zero]
    | cons b u =>
      simp only [List.cons_append,weight,add_sub_add_left_eq_sub]
      exact ih

variable [DecidableEq X]

def score (H : X → X → ℝ) (g : FreeGroup X) := weight H g.toWord

theorem score_bound (ha : ∀ x y, H y x = -H x y) (hp : 0 ≤ M) (hb : ∀ x y, |H x y| ≤ M)
    (g h : FreeGroup X) : |score H (g*h) - score H g - score H h| ≤ 3*M := by
  obtain ⟨a,b,c,hu,hv,hr⟩ := cancellation g.toWord h.toWord isReduced_toWord isReduced_toWord
  have he : (g*h).toWord = a ++ c := by
    have H₁ : g = FreeGroup.mk a * FreeGroup.mk b := by
      rw [mul_mk, ← hu, mk_toWord]
    have H₂ : h = (FreeGroup.mk b)⁻¹ * FreeGroup.mk c := by
      rw [FreeGroup.inv_mk, mul_mk, ← hv,mk_toWord]
    rw [H₁,H₂,mul_assoc,mul_inv_cancel_left,mul_mk,toWord_mk,hr.reduce_eq]
  unfold score
  rw [he,hu,hv]
  have h₁ := abs_le.mp (weight_append hp hb a b)
  have h₂ := abs_le.mp (weight_append hp hb (invRev b) c)
  have h₃ := abs_le.mp (weight_append hp hb a c)
  rw [weight_neg ha] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DenseSpectrum
