module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.Abel

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {X Y Z M : Type} [AddCommGroup M]
abbrev Raw (X M : Type) := List X → M

def head (x : X) (f : Raw X M) : Raw X M := fun l => f (x::l)

def dx (f : Raw X M) : Raw X M
  | [] => 0
  | x::l => f l - dx (head x f) l

def Pure (n : ℕ) (f : Raw X M) := ∀ l : List X, l.length ≠ n → f l = 0

def pre (p : X → Y) (f : Raw Y M) : Raw X M := fun l => f (l.map p)

@[simp] lemma head_add (x : X) (f g : Raw X M) : head x (f+g) = head x f + head x g := rfl
@[simp] lemma head_sub (x : X) (f g : Raw X M) : head x (f-g) = head x f - head x g := rfl
@[simp] lemma head_zero (x : X) : head x (0:Raw X M) = 0 := rfl
@[simp] lemma head_dx (x : X) (f : Raw X M) : head x (dx f) = f - dx (head x f) := rfl

lemma dx_add (f g : Raw X M) : dx (f+g) = dx f + dx g := by
  funext l
  induction l generalizing f g with
  | nil => simp [dx]
  | cons x l ih =>
    rw [Pi.add_apply,dx,dx,dx,head_add,ih,Pi.add_apply,Pi.add_apply]
    abel

lemma dx_zero : dx (0:Raw X M) = 0 := by
  have e := dx_add (0:Raw X M) 0
  rw [zero_add] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

def d : Raw X M →+ Raw X M := ⟨⟨dx,dx_zero⟩,dx_add⟩

def res (p : X → Y) : Raw Y M →+ Raw X M := ⟨⟨pre p,rfl⟩,fun _ _ => rfl⟩
lemma res_apply (p : X → Y) (f : Raw Y M) (l : List X) : res p f l = f (l.map p) := rfl
@[simp] lemma res_id (f : Raw X M) : res id f = f := by funext l; simp [res_apply]
lemma res_res (p : X → Y) (q : Y → Z) (f : Raw Z M) :
    res p (res q f) = res (q ∘ p) f := by funext l; simp [res_apply]
lemma head_res (p : X → Y) (x : X) (f : Raw Y M) :
    head x (res p f) = res p (head (p x) f) := rfl
lemma d_cons (f : Raw X M) (x : X) (l : List X) : d f (x::l) = f l - d (head x f) l := rfl
@[simp] lemma d_nil (f : Raw X M) : d f [] = 0 := rfl
lemma head_d (x : X) (f : Raw X M) : head x (d f) = f - d (head x f) := rfl

@[simp] lemma dd (f : Raw X M) : d (d f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d_cons,head_d,map_sub,Pi.sub_apply,ih,Pi.zero_apply,sub_zero,sub_self,Pi.zero_apply]

lemma res_d (p : X → Y) (f : Raw Y M) : res p (d f) = d (res p f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    change f (l.map p) - res p (d (head (p x) f)) l = _
    rw [ih,d_cons]; rfl

end ProfiniteFibres.Ordinary
