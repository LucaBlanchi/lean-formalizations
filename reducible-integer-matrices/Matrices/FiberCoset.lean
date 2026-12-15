module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace Matrices
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def sectionGroup (Γ : AddSubgroup E) (P : Submodule ℝ E) : AddSubgroup P :=
  Γ.comap ⟨⟨fun x : P => (x : E), rfl⟩, fun _ _ => rfl⟩

/-- An integral lift z, unlike its orthogonal projection, belongs to Γ. -/
def fiberCoset (Γ : AddSubgroup E) (P : Submodule ℝ E) {z : E} (hz : z ∈ Γ) :
    sectionGroup Γ P ≃ {x : Γ // x.val - z ∈ P} where
  toFun a := ⟨⟨z + (a.val : E), Γ.add_mem hz a.property⟩, by
    change z + (a.val : E) - z ∈ P
    rw [add_sub_cancel_left]
    exact a.val.property⟩
  invFun x := ⟨⟨x.val.val - z, x.property⟩, Γ.sub_mem x.val.property hz⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact add_sub_cancel_left z (a.val : E)
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact add_sub_cancel z x.val.val

end Matrices
