module

public import Proofs.Columns

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M} {n : ℕ}

structure Scaling (p : G →* D) (M : Type) [AddCommGroup M] where
  onto : Function.Surjective p
  z : G
  central : ∀ a, Commute (p z) a
  m : ℕ
  action : ∀ a : p.ker, z*a.val = (a^m).val*z
  base : ∀ n : ℕ, ∀ f : Raw p.ker M, Cycle n f →
    Exact n (res (·^m) f - m^n • f)

structure Scaler (p : G →* D) (M : Type) [AddCommGroup M] extends Scaling p M where
  invert : ∀ n : ℕ, (∀ f : Raw p.ker M, Cycle (n+1) f → Exact (n+1) f) ∨
    (1 ≤ m^(n+1) ∧ Inverts p.ker M (n+1) (m^(n+1)-1))

variable (s : Scaling p M)
def Scaling.w (a : D) : D := (p s.z)⁻¹*a
lemma Scaling.hw (a b : D) : s.w (a*b) = a*s.w b := by
  rw [Scaling.w,Scaling.w,← mul_assoc,← mul_assoc,(s.central a).inv_left.eq]

lemma Scaling.shift (h : Column p n F) (x : List D) :
    res s.w F x = res (s.z * ·) (F x) := by
  have e := h.1.atList s.z (x.map s.w)
  rw [List.map_map,show (p s.z * ·) ∘ s.w = id from funext (fun x => mul_inv_cancel_left _ _),
    List.map_id] at e
  exact e.symm

lemma Scaling.compare (h : Column p n F) (x : List D) :
    Exact n (res p.ker.subtype (res s.w F x) - res (·^s.m) (res p.ker.subtype (F x))) := by
  rw [s.shift h,res_res,res_res]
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

lemma Scaling.effect (h : Column p n F) :
    ∃ B, Equi p B ∧ B [] = 0 ∧ v B = res s.w F - s.m^n • F := by
  have hh := (h.move _ s.hw).sub (h.smul (s.m^n))
  apply spread_exact s.onto hh.1 hh.2.1
  intro x
  apply (hh.2.2 x).exact s.onto
  rw [Pi.sub_apply,Pi.smul_apply,map_sub,map_nsmul]
  exact (s.compare h x).trans (s.base _ _ (h.2.2 x).back)

end ProfiniteFibres.Ordinary
