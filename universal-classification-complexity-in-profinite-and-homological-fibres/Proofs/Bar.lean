module

public import Proofs.FinitelyAveraged
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical

abbrev C (G : Type) := List G → ℝ

variable {G D : Type}

def tailAt (f : C G) (x : G) : C G := fun l => f (x::l)

def diff (f : C G) : C G
  | [] => 0
  | x::l => f l - diff (tailAt f x) l

def pull (p : G → D) (f : C D) : C G := fun l => f (l.map p)

def cup (n : ℕ) (f g : C G) : C G := fun l => f (l.take (n+1)) * g (l.drop n)

def HasBound (f : C G) (n : ℕ) (c : ℝ) :=
  ∀ l, l.length = n → |f l| ≤ c

def Good (f : C G) := ∀ n : ℕ, ∃ c : ℝ, HasBound f n c

def Invariant [Group G] (U : Subgroup G) (f : C G) :=
  ∀ x ∈ U, pull (x * ·) f = f

variable {f g : C G} {n : ℕ} {a b : ℝ}

lemma head_diff (f : C G) (x : G) : tailAt (diff f) x = f - diff (tailAt f x) := rfl
lemma head_sub (f g : C G) (x : G) : tailAt (f-g) x = tailAt f x - tailAt g x := rfl

lemma diff_sub (f g : C G) : diff (f-g) = diff f - diff g := by
  funext l
  induction l generalizing f g with
  | nil => simp [diff]
  | cons x l ih =>
    rw [Pi.sub_apply,diff,diff,diff,head_sub,ih,Pi.sub_apply,Pi.sub_apply]
    ring

lemma diff_zero : diff (0:C G) = 0 := by
  simpa only [sub_self] using diff_sub (0:C G) 0

lemma diff_diff (f : C G) : diff (diff f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [diff,head_diff,diff_sub,Pi.sub_apply,ih,Pi.zero_apply,sub_zero,sub_self,Pi.zero_apply]

lemma pull_diff (p : G → D) (f : C D) : pull p (diff f) = diff (pull p f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    change f (l.map p) - pull p (diff (tailAt f (p x))) l = _
    rw [ih,diff]
    rfl

lemma pull_cup (p : G → D) (n : ℕ) (f g : C D) :
    pull p (cup n f g) = cup n (pull p f) (pull p g) := by
  funext l; simp [pull,cup,List.map_take,List.map_drop]

lemma HasBound.head (h : HasBound f (n+1) a) (x : G) :
    HasBound (tailAt f x) n a := fun l hl => h _ (by simp [hl])

lemma Good.head (h : Good f) (x : G) : Good (tailAt f x) := by
  intro n
  obtain ⟨c,hc⟩ := h (n+1)
  exact ⟨_,hc.head x⟩

lemma HasBound.sub (h : HasBound f n a) (k : HasBound g n b) :
    HasBound (f-g) n (a+b) :=
  fun l hl => (abs_sub _ _).trans (add_le_add (h l hl) (k l hl))

lemma Good.sub (h : Good f) (k : Good g) : Good (f-g) := by
  intro n
  obtain ⟨c,hc⟩ := h n
  obtain ⟨d,hd⟩ := k n
  exact ⟨_,hc.sub hd⟩

lemma HasBound.diff (h : HasBound f n a) : HasBound (diff f) (n+1) ((n+1:ℕ)*a) := by
  induction n generalizing f with
  | zero =>
    rintro (_|⟨x,l⟩) hl
    · simp at hl
    · simp at hl; subst l; simpa [ProfiniteFibres.Bounded.diff] using h [] rfl
  | succ n ih =>
    rintro (_|⟨x,l⟩) hl
    · simp at hl
    simp at hl
    rw [ProfiniteFibres.Bounded.diff]
    apply (abs_sub _ _).trans
    apply (add_le_add (h l hl) (ih (h.head x) l hl)).trans
    push_cast; exact le_of_eq (by ring)

lemma Good.diff (h : Good f) : Good (diff f) := by
  intro n
  cases n with
  | zero =>
    exact ⟨0,fun l hl => by rw [List.length_eq_zero_iff.mp hl]; simp [ProfiniteFibres.Bounded.diff]⟩
  | succ n =>
    obtain ⟨c,hc⟩ := h n
    exact ⟨_,hc.diff⟩

end ProfiniteFibres.Bounded
