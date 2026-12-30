module

public import Proofs.ChainsComparison

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {A G D M : Type} [CommGroup A] [Group G] [Group D] [AddCommGroup M]
  {n : ℕ} {f : Raw A M}

abbrev shiftK (a : A) (f : Raw A M) := K id (a * ·) f

lemma shiftK_inv (a : A) (hi : Invariant f) : Invariant (shiftK a f) := by
  intro b
  change res (b * ·) (K id (a * ·) f) = _
  rw [res_k,show (a * ·) ∘ (b * ·) = (b * ·) ∘ (a * ·) from funext (mul_left_comm a b),
    show id ∘ (b * ·) = (b * ·) ∘ id from rfl,← k_res id (a * ·) (b * ·),hi.eq]

lemma shiftK_d (a : A) (hi : Invariant f) : shiftK a (d f) = -d (shiftK a f) := by
  have hh := prism id (a * ·) f
  rw [hi.eq,res_id,sub_self] at hh
  exact eq_neg_of_add_eq_zero_right hh

def box (a b c e : A) (f : Raw A M) := shiftK a (shiftK b (shiftK c (shiftK e f))) [1]

variable (a b c e : A)

lemma box_post {N : Type} [AddCommGroup N] (u : M →+ N) (f : Raw A M) :
    u (box a b c e f) = box a b c e (post u f) := by
  unfold box shiftK
  rw [← post_k,← post_k,← post_k,← post_k]; rfl

def cube := box a b c e (simplex ℤ 4)

lemma cube_closed : Closed 4 (cube a b c e) := by
  unfold cube
  constructor
  · change (proj ℤ 4).toAddMonoidHom _ = _
    rw [box_post,proj_simplex]
  change (bd ℤ (3+1)).toAddMonoidHom _ = 0
  rw [box_post,bd_simplex]
  let f := simplex (G:=A) ℤ 3
  have hf := simplex_inv (G:=A) ℤ 3
  change box a b c e (d f) = 0
  unfold box
  rw [shiftK_d e hf,show shiftK c (-d (shiftK e f)) = -shiftK c (d (shiftK e f)) from map_neg (K _ _) _,
    shiftK_d c (shiftK_inv e hf),neg_neg,shiftK_d b (shiftK_inv c (shiftK_inv e hf)),
    show shiftK a (-d _) = -shiftK a (d (shiftK b (shiftK c (shiftK e f)))) from map_neg (K _ _) _,
    shiftK_d a (shiftK_inv b (shiftK_inv c (shiftK_inv e hf))),neg_neg]
  rw [d_cons,d_nil,sub_zero]; rfl

lemma eval_cube {f : Raw A M} (hf : Cycle 4 f) : eval ℤ f (cube a b c e) = box a b c e f := by
  change (eval ℤ f).toAddMonoidHom (box _ _ _ _ _) = _
  rw [box_post,on_simplex ℤ hf.1 hf.2.1]

end Chains
end ProfiniteFibres.Ordinary
