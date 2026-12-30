module
public import Proofs.Volume.Evaluate

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

lemma append (x y z : F) (h : ∀ t, prim volume t z = 0) :
    prim volume x (y*z) = prim volume x y + volume x y z := by
  have e := prim_eq vol_form x y z
  rw [h,h] at e
  linarith

lemma c_value : q volume c = -2 * D η := by
  have g (i : Bool) (x : F) := prim_gen vol_form x i
  have f (i : Bool) (x : F) := prim_invgen vol_form x i
  have h₁ : prim volume fa fb = D (2-η) := by
    rw [show fb = b*a from rfl,append _ _ a (show ∀ x, prim volume x a = 0 from g false),calc₁,show prim volume fa b = 0 from g true _,zero_add]
  have h₂ : prim volume (fa*fb) fa⁻¹ = D (1+η) + D (1-η) := by
    rw [show fa⁻¹ = a⁻¹*b⁻¹*a⁻¹ by simp [fa,mul_assoc],append _ _ a⁻¹ (show ∀ x, prim volume x a⁻¹ = 0 from f false),
      append _ _ b⁻¹ (show ∀ x, prim volume x b⁻¹ = 0 from f true),calc₂,calc₃,show prim volume (fa*fb) a⁻¹ = 0 from f false _,zero_add]
  have h₃ : prim volume (fa*fb*fa⁻¹) fb⁻¹ = 0 := by
    rw [show fb⁻¹ = a⁻¹*b⁻¹ by simp [fb],append _ _ b⁻¹ (show ∀ x, prim volume x b⁻¹ = 0 from f true),calc₅,add_zero]
    exact f false _
  have h₄ : prim volume fa fa⁻¹ = D η := by
    have e : volume fa (a⁻¹*b⁻¹) a⁻¹ = 0 := by
      rw [ratio,show fa*(a⁻¹*b⁻¹)*a⁻¹ = 1 by unfold fa;group]
      simp [o]
    rw [show fa⁻¹ = a⁻¹*b⁻¹*a⁻¹ by simp [fa,mul_assoc],append _ _ a⁻¹ (show ∀ x, prim volume x a⁻¹ = 0 from f false),
      append _ _ b⁻¹ (show ∀ x, prim volume x b⁻¹ = 0 from f true),calc₄,e,show prim volume fa a⁻¹ = 0 from f false _,zero_add,add_zero]
  have h₅ : prim volume fb fb⁻¹ = 0 := by
    have e : volume fb a⁻¹ b⁻¹ = 0 := by
      rw [ratio,show fb*a⁻¹*b⁻¹ = 1 by unfold fb;group]
      simp [o]
    rw [show fb⁻¹ = a⁻¹*b⁻¹ by simp [fb],append _ _ b⁻¹ (show ∀ x, prim volume x b⁻¹ = 0 from f true),e,add_zero]
    exact f false _
  have s := q_add vol_form vol_phi
  have ea := s a a⁻¹
  have eb := s b b⁻¹
  simp only [map_inv,φa,φb,h₄,h₅,mul_inv_cancel,show q volume 1 = 0 by simp [q]] at ea eb
  rw [c,s,s,s,map_inv,map_mul,map_mul,map_mul,map_inv,map_inv,φa,φb,h₁,h₂,h₃,D_mirror,D_flip]
  simp only [a,b,g,f] at ea eb ⊢
  linarith

end ZeroSeminorm.Vol
