module

public import Proofs.Alternating

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {A R : Type} [CommGroup A] [CommRing R]

variable (f g : Alt A R) (a b c d : A)

lemma pair_four (hd : ∀ x, f.B d x = 0) (x y z t : A) :
    shiftK d (four f g) [x,y,z,t] = tri f x y z * (2*g.B d (t/z)) := by
  have hh (u) : f.B u d = 0 := by rw [f.swap,hd,neg_zero]
  simp only [shiftK,k_cons,k_nil,res_apply,head,List.map_cons,List.map_nil,id_eq,four,tri,
    mul_div_mul_left_eq_div,mul_div_cancel_right,hh,hd]
  rw [g.swap (t/z) d]; ring

lemma pair_three (hd : ∀ x, f.B d x = 0) (hc : ∀ x, f.B c x = 0) (x y z : A) :
    shiftK c (shiftK d (four f g)) [x,y,z] = tri f x y z * (2*g.B d c) := by
  have hh (u) : f.B u c = 0 := by rw [f.swap,hc,neg_zero]
  let F := shiftK d (four f g)
  change F [x,c*x,c*y,c*z] - (F [x,y,c*y,c*z] - (F [x,y,z,c*z] - 0)) = _
  unfold F
  simp only [pair_four f g d hd,tri,mul_div_mul_left_eq_div,mul_div_cancel_right,hh,hc]
  ring

lemma pair_two (hd : ∀ x, f.B d x = 0) (hc : ∀ x, f.B c x = 0) (x y : A) :
    shiftK b (shiftK c (shiftK d (four f g))) [x,y] =
      (2*f.B b (y/x)) * (2*g.B d c) := by
  let F := shiftK c (shiftK d (four f g))
  change F [x,b*x,b*y] - (F [x,y,b*y] - 0) = _
  unfold F
  rw [pair_three _ _ _ _ hd hc,pair_three _ _ _ _ hd hc]
  simp only [tri,mul_div_mul_left_eq_div,mul_div_cancel_right]
  rw [f.swap (y/x) b]; ring

lemma pair_box (hd : ∀ x, f.B d x = 0) (hc : ∀ x, f.B c x = 0)
    (hf : f.B a b = 1) (hg : g.B c d = 1) : box a b c d (four f g) = 4 := by
  change shiftK b (shiftK c (shiftK d (four f g))) [1,a*1] - 0 = _
  rw [pair_two _ _ _ _ _ hd hc,mul_one,div_one,f.swap b,hf,g.swap d,hg]; ring

end Chains
end ProfiniteFibres.Ordinary
