module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open FreeGroup List

variable {α : Type} {a b u : List (α × Bool)}

theorem cancelled {a b : List (α × Bool)} (ha : IsReduced a) (hb : IsReduced b) :
    ∃ c d, c <+: a ∧ d <:+ b ∧ a.length ≤ c.length + b.length ∧
    b.length ≤ d.length + a.length ∧ IsReduced (c ++ d) ∧ mk a * mk b = mk (c ++ d) := by
  by_cases h : IsReduced (a ++ b)
  · exact ⟨a,b,by simp,by simp,by omega,by omega,h,mul_mk⟩
  rw [FreeGroup.IsReduced,isChain_append] at h
  have hh : ¬ (∀ x ∈ a.getLast?, ∀ y ∈ b.head?, x.1 = y.1 → x.2 = y.2) := fun H => h ⟨ha,hb,H⟩
  push Not at hh
  obtain ⟨x,hx,y,hy,he,hn⟩ := hh
  obtain ⟨a',rfl⟩ := getLast?_eq_some_iff.mp hx
  obtain ⟨b',rfl⟩ := head?_eq_some_iff.mp hy
  have hi : [y] = invRev [x] := by
    rcases x with ⟨r,s⟩
    rcases y with ⟨t,z⟩
    dsimp at he hn
    cases s <;> cases z <;> simp_all only [not_true_eq_false,invRev] <;> rfl
  obtain ⟨c,d,hc,hd,h₁,h₂,hr,hg⟩ :=
    cancelled (a:=a') (b:=b') (ha.infix ⟨[],[x],by simp⟩) (hb.infix ⟨[y],[],by simp⟩)
  refine ⟨c,d,hc.trans ⟨[x],rfl⟩,hd.trans ⟨[y],rfl⟩,?_,?_,hr,?_⟩
  · simp only [length_append,length_nil,length_cons]; omega
  · simp only [length_append,length_nil,length_cons]; omega
  · rw [← hg,show y :: b' = [y] ++ b' from rfl,← mul_mk,← mul_mk,hi,← inv_mk,mul_assoc,
        mul_inv_cancel_left]
termination_by a.length
decreasing_by subst_vars; simp

abbrev copies (u : List (α × Bool)) (n : ℕ) := (replicate n u).flatten

theorem copies_mk (u : List (α × Bool)) (n : ℕ) : mk (copies u n) = mk u ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',← ih,mul_mk]
    simp [copies,replicate_succ]


lemma partial_copy {n : ℕ} (h : a <+: copies u n) (ha : a ≠ []) :
    ∃ k : ℕ, ∃ d, d <+: u ∧ d.getLast? = a.getLast? ∧ mk a = mk u ^ k * mk d := by
  induction n generalizing a with
  | zero => simp [copies,ha] at h
  | succ n ih =>
    rw [copies,replicate_succ,flatten_cons] at h
    rcases prefix_or_prefix_of_prefix h (show u <+: _ from ⟨_,rfl⟩) with he|he
    · exact ⟨0,a,he,rfl,by simp⟩
    obtain ⟨b,rfl⟩ := he
    by_cases hn : b = []
    · subst b; exact ⟨0,u,by simp,by simp,by simp⟩
    have hh : b <+: copies u n := by
      obtain ⟨v,hv⟩ := h
      rw [append_assoc] at hv
      exact ⟨v,append_cancel_left hv⟩
    obtain ⟨k,d,hd,hl,hk⟩ := ih hh hn
    exact ⟨k+1,d,hd,by rw [hl,getLast?_append]; cases h' : b.getLast?; exact False.elim (hn (getLast?_eq_none_iff.mp h')); rfl,by rw [← mul_mk,hk,pow_succ',mul_assoc]⟩

lemma last_index {x : α × Bool} (h : a <+: u) (hx : a.getLast? = some x) :
    u[a.length-1]? = some x ∧ a.length ≠ 0 := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨r,rfl⟩ := getLast?_eq_some_iff.mp hx
  simp

lemma unique_end (hu : u.Nodup) {x : α × Bool} (h : a <+: u) (hx : a.getLast? = some x)
    (k : b <+: u) (hy : b.getLast? = some x) : a = b := by
  obtain ⟨ha,ha'⟩ := last_index h hx
  obtain ⟨hb,hb'⟩ := last_index k hy
  have hh := hu.eq_of_getElem?_eq (by have := h.length_le; omega) (ha.trans hb.symm)
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := k
  exact append_inj_left (hv.trans hw.symm) (by omega)

end ProfiniteFibres.Surface
