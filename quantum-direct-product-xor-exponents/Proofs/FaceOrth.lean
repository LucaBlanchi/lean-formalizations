module

public import Proofs.Faces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Orthogonality from a single missed pair and the independent sign. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {l : ℕ}


def depends (T : Finset (Fin n)) (v : Vec (Label n h)) :=
  ∀ a c, a ∉ T → c ∉ T → ∀ x, v (rename (Equiv.swap a c) x) = v x

theorem depends.attach (hv : depends T f) (i : Fin n) : depends (insert i T) (oracle i f) := by
  intro a c ha hc x
  simp only [mem_insert,not_or] at ha hc
  simp [oracle,op,flip,hv a c ha.2 hc.2,Equiv.swap_apply_of_ne_of_ne (Ne.symm ha.1) (Ne.symm hc.1)]

theorem Face.low (hg : Face S j g) {U : Finset (Fin n)} (hf : Face U l f)
    {v : Vec (Label n h)} (hw : depends T v) (lt : #T+j < l) :
    dot g (diag v f) = 0 := by
  induction hf generalizing v T with
  | start =>
    obtain ⟨a,c,_,_,ha,hc,e⟩ := hg.missed lt
    have H := Equiv.sum_comp (rename (h:=h) (Equiv.swap a c))
      (fun x => g x * diag v 1 x)
    simp only [diag_apply,Pi.one_apply,mul_one,e,hw a c ha hc,neg_mul,sum_neg_distrib] at H
    simp only [dot,diag_apply,Pi.one_apply,mul_one];linarith
  | @more i k A l w hf hi hk ne ih =>
    have e : diag v (link i k w) = diag (oracle i v) w - diag (oracle k v) w := by
      ext;simp [link_at,oracle,op,flip];ring
    have ht (a : Fin n) : #(insert a T)+j < l+1 := by have := card_insert_le a T;omega
    rw [e,dot_comm,dot_sub,dot_comm _ g,dot_comm _ g,ih (hw.attach i) (ht i),ih (hw.attach k) (ht k),sub_zero]

theorem Face.ortho (hg : Face S j g) (hf : Face T l f) (ne : j ≠ l) :
    dot g f = 0 := by
  have H (g f : Vec (Label n h)) {S T a c} (u : Face S a g) (v : Face T c f) (lt : a<c) :
      dot g f = 0 := by
    have he : diag 1 f=f := by ext;simp
    rw [←he]
    exact u.low v (T:=∅) (by intro a b _ _ x;rfl) (by simp [lt])
  rcases ne.lt_or_gt with he|he
  · exact H _ _ hg hf he
  rw [dot_comm];exact H _ _ hf hg he

theorem flip_dot (a c : Vec (Label n h)) : dot (flip a) c = dot a (flip c) := by
  simp [dot,flip,mul_left_comm,mul_comm]

theorem Face.cross (hg : Face S j g) (hf : Face T l f) :
    dot g (flip f) = 0 := by
  rcases lt_trichotomy j l with he|he|he
  · exact hg.low hf (T:=∅) (by intro a b _ _ x;rfl) (by simp [he])
  · subst l
    have e : (-1:ℝ)^(h-j)*(-1:ℝ)^(h-j)=1 := by rw [←mul_pow];norm_num
    have H := Equiv.sum_comp (negate (n:=n) (h:=h)) (fun x => g x * flip f x)
    have hh (x) : g (negate x)*flip f (negate x) = -(g x*flip f x) := by
      rw [hg.parity,flip,diag_apply,hf.parity,negate_target,diag_apply]
      linear_combination -(g x * target x * f x)*e
    simp only [hh,sum_neg_distrib] at H
    unfold dot;linarith
  rw [← flip_dot,dot_comm]
  exact hf.low hg (T:=∅) (by intro a b _ _ x;rfl) (by simp [he])

end DirectProduct.Layers
