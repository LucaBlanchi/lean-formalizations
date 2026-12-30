module

public import Proofs.Finite
public import Mathlib.GroupTheory.ResiduallyFinite

@[expose] public noncomputable section

namespace ProfiniteFibres

open SemidirectProduct

variable {W A : Type} [Group W] [Group A]

/-- Test the action and all translates of a finite quotient of the kernel at once. -/
def flow (α : W →* MulAut A) {D : Type} [Group D] (x : SemidirectProduct A W α)
    (p : (A →* D) × D) : (A →* D) × D :=
  let f := probeAction α D x.right p.1
  (f, f x.left * p.2)

lemma flow_one (α : W →* MulAut A) {D : Type} [Group D] (p : (A →* D) × D) :
    flow α 1 p = p := by
  change (probeAction α D 1 p.1, probeAction α D 1 p.1 1 * p.2) = _
  simp

lemma flow_mul (α : W →* MulAut A) {D : Type} [Group D] (x y : SemidirectProduct A W α)
    (p : (A →* D) × D) : flow α (x*y) p = flow α x (flow α y p) := by
  simp only [flow,mul_right,mul_left,map_mul,Equiv.Perm.mul_apply,mul_assoc]
  simp [probeAction]

def detect (α : W →* MulAut A) (D : Type) [Group D] :
    SemidirectProduct A W α →* Equiv.Perm ((A →* D) × D) where
  toFun x :=
    { toFun := flow α x
      invFun := flow α x⁻¹
      left_inv := fun _ => by rw [← flow_mul,inv_mul_cancel,flow_one]
      right_inv := fun _ => by rw [← flow_mul,mul_inv_cancel,flow_one] }
  map_one' := Equiv.ext (flow_one α)
  map_mul' x y := Equiv.ext (flow_mul α x y)

lemma residual_probes [Group.ResiduallyFinite A]
    (hF : ∀ F : Type, [Group F] → [Finite F] → Finite (A →* F))
    [Group.ResiduallyFinite W] (α : W →* MulAut A) :
    Group.ResiduallyFinite (SemidirectProduct A W α) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  rintro ⟨a,w⟩ h
  by_cases hw : w = 1
  · subst w
    have ha : a ≠ 1 := by intro he; subst a; exact h rfl
    obtain ⟨K,hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem a ha
    let D := A ⧸ K.toSubgroup
    let f : A →* D := QuotientGroup.mk' K.toSubgroup
    have := hF D
    refine ⟨_,_,inferInstance,detect α D,?_⟩
    intro he
    have e := congrArg Prod.snd (Equiv.congr_fun he (f,1))
    change (probeAction α D 1 f) a * 1 = (1:D) at e
    simp only [map_one,Equiv.Perm.one_apply,mul_one] at e
    exact hK ((QuotientGroup.eq_one_iff _).mp e)
  · obtain ⟨K,hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem w hw
    exact ⟨_,_,inferInstance,(QuotientGroup.mk' K.toSubgroup).comp rightHom,
      fun he => hK ((QuotientGroup.eq_one_iff _).mp he)⟩

lemma residual_base [Group.ResiduallyFinite A] [Group.FG A]
    [Group.ResiduallyFinite W] (α : W →* MulAut A) :
    Group.ResiduallyFinite (SemidirectProduct A W α) := residual_probes (fun F => finite_probes A F) α

end ProfiniteFibres
