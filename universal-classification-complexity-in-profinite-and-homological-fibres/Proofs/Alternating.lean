module

public import Proofs.Cube
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {A R : Type} [CommGroup A] [CommRing R]

structure Alt (A R : Type) [CommGroup A] [CommRing R] where
  B : A → A → R
  mul : ∀ a b c, B (a*b) c = B a c + B b c
  swap : ∀ a b, B a b = - B b a

variable (f g : Alt A R) (a b c d e : A)

lemma Alt.right : f.B a (b*c) = f.B a b + f.B a c := by
  rw [f.swap,f.mul,f.swap b,f.swap c]; abel

def tri := f.B (b/a) (c/b)

lemma tri_shift : tri f (d*a) (d*b) (d*c) = tri f a b c := by
  simp [tri]

lemma tri_cocycle : tri f b c d - tri f a c d + tri f a b d - tri f a b c = 0 := by
  unfold tri
  have he : c/a = b/a*(c/b) := by rw [mul_comm,div_mul_div_cancel]
  have hd : d/b = c/b*(d/c) := by rw [mul_comm,div_mul_div_cancel]
  rw [he,hd,f.mul,f.right]; abel

def four (f g : Alt A R) : Raw A R
  | [a,b,c,d,e] => tri f a b c * tri g c d e
  | _ => 0

lemma four_pure : Pure 5 (four f g) := by
  intro l hl
  unfold four
  split
  · simp at hl
  rfl

lemma four_cycle : Ordinary.d (four f g) = 0 := by
  funext l
  by_cases hh : l.length = 6
  · obtain ⟨a,b,c,d,e,x,rfl⟩ : ∃ a b c d e x, l = [a,b,c,d,e,x] := by
      rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨x,_|l⟩⟩⟩⟩⟩⟩ <;> simp_all
    simp only [d_cons,d_nil,head,four,Pi.zero_apply]
    have he := tri_cocycle f a b c d
    have hh := tri_cocycle g c d e x
    linear_combination tri g d e x * he + tri f a b c * hh
  exact (four_pure f g).d _ hh

lemma four_inv : Invariant (four f g) := by
  intro x; funext l
  by_cases hh : l.length = 5
  · obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e, l = [a,b,c,d,e] := by
      rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|l⟩⟩⟩⟩⟩ <;> simp_all
    simp only [pre,List.map_cons,List.map_nil,four,tri_shift]
  exact ((four_pure f g).res _ _ hh).trans ((four_pure f g) _ hh).symm

end Chains
end ProfiniteFibres.Ordinary
