module

public import Proofs.TwistRows
public import Proofs.Scaler

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable (s : Scaling p M) (t : Triv p ρ)

include t in
lemma inter_z : Inter ρ ρ (op ρ s.z) := by
  intro a
  rw [← op_mul,← op_mul]
  exact t.same _ _ (by rw [map_mul,map_mul,(s.central _).eq])

lemma shift (h : Row p ρ n F) (x : List D) :
    applyTo (op ρ s.z) (res s.w F) x = res (s.z * ·) (F x) := by
  have e := h.1.val s.z (x.map s.w)
  rw [List.map_map,show (p s.z * ·) ∘ s.w = id from funext (fun x => mul_inv_cancel_left _ _),
    List.map_id] at e
  exact e.symm

lemma compare (h : Row p ρ n F) (x : List D) :
    Exact n (res p.ker.subtype (applyTo (op ρ s.z) (res s.w F) x) - res (·^s.m) (res p.ker.subtype (F x))) := by
  rw [shift s h,res_res,res_res]
  let a := p.ker.subtype ∘ (·^s.m)
  let b := (s.z * ·) ∘ p.ker.subtype
  let f := F x
  have hf := h.2.2 x
  refine ⟨K a b f,hf.1.step_down _ _,?_,rfl,?_⟩
  · intro c
    change res (c * ·) (K a b f) = _
    have e := congrArg (K a b) (hf.2.1 (c^s.m))
    have ea : a ∘ (c * ·) = ((c^s.m).val * ·) ∘ a := by
      funext y
      apply mul_right_cancel (b:=s.z)
      change ((c*y)^s.m).val*s.z = (c^s.m).val*(y^s.m).val*s.z
      rw [← s.action,Subgroup.coe_mul,← mul_assoc,s.action,mul_assoc,s.action,mul_assoc]
    have eb : b ∘ (c * ·) = ((c^s.m).val * ·) ∘ b := by
      funext y
      change s.z*(c.val*y.val) = (c^s.m).val*(s.z*y.val)
      rw [← mul_assoc,s.action,mul_assoc]
    rw [k_res] at e
    rw [res_k,ea,eb]
    exact e
  have e := prism a b (F x)
  rw [hf.2.2,map_zero,add_zero] at e
  exact e

lemma move (h : Diagonal p ρ F) : Diagonal p ρ (res s.w F) := by
  intro a
  change post (res (a * ·)) (res (p a * ·) (res s.w F)) = _
  rw [res_res,show s.w ∘ (p a * ·) = (p a * ·) ∘ s.w from funext (s.hw _),
    ← res_res,post_res,post_res]
  exact congrArg (res s.w) (h _)

include t in
lemma effect (h : Row p ρ n F) :
    ∃ B, Diagonal p ρ B ∧ B [] = 0 ∧
      v B = applyTo (op ρ s.z) (res s.w F) - s.m^n • F := by
  have hh : Row p ρ n (res s.w F) := ⟨move s h.1,h.2.1,fun _ => h.2.2 _⟩
  have hc := (hh.act (inter_z s t) t).sub (h.smul (s.m^n))
  apply spread_exact s.onto t hc.1 hc.2.1
  intro x
  apply (hc.2.2 x).exact s.onto
  rw [Pi.sub_apply,Pi.smul_apply,map_sub,map_nsmul]
  exact (compare s h x).trans (s.base _ _ (h.2.2 x).back)

end ProfiniteFibres.Ordinary.Twisted
