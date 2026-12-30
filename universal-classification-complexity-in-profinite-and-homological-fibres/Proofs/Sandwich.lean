module

public import Proofs.Reduction
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open FreeGroup List

variable {α : Type} {a b u : List (α × Bool)}

lemma mirror_reduced (h : IsReduced a) : IsReduced (invRev a) :=
  FreeGroup.IsReduced.of_reduce_eq (by rw [reduce_invRev,h.reduce_eq])

lemma mirror_head {x : α × Bool} :
    (invRev a).head? = some x ↔ a.getLast? = some (x.1,!x.2) := by
  simp [invRev,List.head?_reverse]
  cases a.getLast? with
  | none => simp
  | some y =>
    rcases x with ⟨i,p⟩
    rcases y with ⟨j,q⟩
    cases p <;> cases q <;> simp

lemma joined {n : ℕ} (h : a <+: copies u n) (k : b <+: copies u n) (hu : u.Nodup)
    (hr : IsCyclicallyReduced u) (hn : mk a * (mk b)⁻¹ ∉ Subgroup.zpowers (mk u)) :
    IsReduced (a ++ invRev b) := by
  have ha := (hr.flatten_replicate n).isReduced.infix h.isInfix
  have hb := (hr.flatten_replicate n).isReduced.infix k.isInfix
  apply IsChain.append ha (mirror_reduced hb)
  intro x hx y hy he
  by_contra hn'
  have hy' := mirror_head.mp hy
  have e : (y.1,!y.2) = x := by
    rcases x with ⟨i,p⟩
    rcases y with ⟨j,q⟩
    cases p <;> cases q <;> simp_all only [not_true_eq_false] <;> simp_all
  rw [e] at hy'
  obtain ⟨s,c,hc,h₁,h₂⟩ := partial_copy h (by intro h'; subst a; cases hx)
  obtain ⟨t,d,hd,h₃,h₄⟩ := partial_copy k (by intro h'; subst b; cases hy')
  have := unique_end hu hc (h₁.trans hx) hd (h₃.trans hy')
  apply hn
  rw [h₂,h₄,this,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
    (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))

theorem middle {n : ℕ} (hu : u.Nodup) (hr : IsCyclicallyReduced u)
    (g : FreeGroup α) (hn : g ∉ Subgroup.zpowers (mk u))
    (hl : g.toWord.length < (copies u n).length) :
    ∃ c d e, c <+: copies u n ∧ e <+: copies u n ∧ c ≠ [] ∧ e ≠ [] ∧
    IsReduced (c ++ d ++ invRev e) ∧
    mk u ^ n * g * (mk u ^ n)⁻¹ = mk (c ++ d ++ invRev e) := by
  let v := copies u n
  have hv : IsReduced v := (hr.flatten_replicate n).isReduced
  obtain ⟨c,b,hc,hb,h₁,_,hr',he⟩ := cancelled hv (isReduced_toWord (x:=g))
  obtain ⟨d,w,hd,hw,_,h₂,hr'',he'⟩ := cancelled (isReduced_toWord.infix hb.isInfix) (mirror_reduced hv)
  have he'' : mk u ^ n * g * (mk u ^ n)⁻¹ = mk (c ++ d ++ w) := by
    rw [mk_toWord] at he
    rw [← copies_mk]
    change mk v * g * (mk v)⁻¹ = _
    rw [he,← mul_mk,inv_mk,mul_assoc,he',mul_mk,append_assoc]
  let e := invRev w
  have ew : w = invRev e := invRev_invRev.symm
  have hk : e <+: v := by
    obtain ⟨l,hl'⟩ := hw
    exact ⟨invRev l,by rw [← invRev_append,hl',invRev_invRev]⟩
  rw [ew] at he'' hr''
  have h₃ := hb.length_le
  rw [invRev_length,ew,invRev_length] at h₂
  change g.toWord.length < v.length at hl
  refine ⟨c,d,e,hc,hk,by intro h'; rw [h',length_nil] at h₁; omega,
    by intro h'; rw [h',length_nil] at h₂; omega,?_,he''⟩
  by_cases hem : d = []
  · rw [hem,append_nil] at he'' ⊢
    apply joined hc hk hu hr
    rw [inv_mk,mul_mk,← he'']
    intro h
    have H := (Subgroup.zpowers (mk u)).pow_mem (Subgroup.mem_zpowers _) n
    apply hn
    simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using (Subgroup.zpowers (mk u)).mul_mem
      ((Subgroup.zpowers (mk u)).mul_mem ((Subgroup.zpowers (mk u)).inv_mem H) h) H
  obtain ⟨l,rfl⟩ := hd
  exact FreeGroup.IsReduced.append_overlap (hr'.infix ⟨[],l,by simp⟩) hr'' hem


lemma copy_length (hu : u ≠ []) (n : ℕ) : n ≤ (copies u n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [copies,replicate_succ,flatten_cons,length_append]
    have := length_pos_iff.mpr hu
    unfold copies at ih
    omega

lemma leading {n : ℕ} (h : a <+: copies u n) (ha : a ≠ []) : a.head? = u.head? := by
  cases a with
  | nil => contradiction
  | cons x a =>
    obtain ⟨l,h⟩ := h
    cases n with
    | zero => simp [copies] at h
    | succ n =>
      cases u with
      | nil => simp [copies] at h
      | cons y u =>
        rw [copies,replicate_succ,flatten_cons] at h
        exact congrArg some (cons.inj h).1

lemma ends (hu : u.Nodup) (hr : IsCyclicallyReduced u) {x : α × Bool} (hx : u.head? = some x)
    (g : FreeGroup α) (hn : g ∉ Subgroup.zpowers (mk u)) {n : ℕ} (hl : g.toWord.length < n) :
    let w := (mk u ^ n * g * (mk u ^ n)⁻¹).toWord
    w.head? = some x ∧ (invRev w).head? = some x := by
  obtain ⟨c,d,e,hc,he,h₁,h₂,hr',hh⟩ := middle hu hr g hn
    (hl.trans_le (copy_length (by intro h'; rw [h'] at hx; cases hx) _))
  dsimp only
  rw [hh,toWord_mk,hr'.reduce_eq,invRev_append,invRev_invRev,append_assoc]
  constructor
  · rw [head?_append,leading hc h₁,hx]; rfl
  · rw [head?_append,leading he h₂,hx]; rfl

end ProfiniteFibres.Surface
