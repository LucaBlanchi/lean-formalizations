module

public import Proofs.Presentation

@[expose] public noncomputable section

namespace FoxPolytopes

def invol : Equiv.Perm (ℤ × ℤ) :=
  ⟨fun (u,v) => (-u,-v),fun (u,v) => (-u,-v),by rintro ⟨u,v⟩; simp,by rintro ⟨u,v⟩; simp⟩

def turn : Equiv.Perm (ℤ × ℤ) :=
  ⟨fun (u,v) => (1-v,u-v),fun (u,v) => (1-u+v,1-u),
    by rintro ⟨u,v⟩; simp,by rintro ⟨u,v⟩; simp⟩

lemma invol_sq : invol^2 = 1 := by ext ⟨u,v⟩ <;> simp [pow_succ,invol]
lemma turn_cube : turn^3 = 1 := by ext ⟨u,v⟩ <;> simp [pow_succ,turn]

def affine (ι : Type) : Model ι →* Equiv.Perm (ℤ × ℤ) :=
  extendModel invol turn (fun _ => 1) (invol_sq.trans turn_cube.symm) (by simp)

def c (ι : Type) := a ι * b ι * (a ι)⁻¹ * (b ι)⁻¹

lemma translation (ι : Type) (u v : ℤ) : affine ι (c ι) (u,v) = (u-2,v) := by
  simp [c,affine,invol,turn]; omega

lemma translations (ι : Type) (n : ℕ) : affine ι (c ι ^ n) (0,0) = (-2*(n:ℤ),0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',map_mul,Equiv.Perm.mul_apply,ih,translation]
    simp; omega

def modelLifts (ι : Type) [Fintype ι] : Lifts (coord ι) where
  onto := coord_surj ι
  c := c ι
  invisible := by simp [c, mul_right_comm (coord ι (a ι)) (coord ι (b ι))]
  infinite := by
    intro n m h
    have hh := congrArg (fun x => affine ι x (0,0)) h
    change affine ι (c ι ^ n) (0,0) = affine ι (c ι ^ m) (0,0) at hh
    simp only [translations,Prod.mk.injEq] at hh
    omega

end FoxPolytopes
