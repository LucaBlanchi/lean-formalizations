module

public import Matrices.PrescribedFiniteIntegral
public import Matrices.PrescribedFiniteCoordinates

@[expose] public section

namespace Matrices.Prescribed.FinCoords
open NumberField Matrix Module
noncomputable section
variable {K : Type} [Field K] [NumberField K] {n a : ℕ} (e : FinCoords K n a)
    (g : FiniteAdelicGL ℚ n)

def lattice : FinLattice K a where
  carrier := {x | integralVec (g.val *ᵥ e.u.symm x)}
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero,Matrix.mulVec_zero];exact fun _ => (finInt ℚ).zero_mem
  add_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq,map_add,Matrix.mulVec_add];exact integralVec.add hx hy
  smul_mem' := by
    intro c x hx
    rw [Set.mem_ofPred_eq,map_zsmul,Matrix.mulVec_smul]
    exact fun i => (finInt ℚ).toAddSubgroup.zsmul_mem (hx i) _

theorem thick : Thick (e.lattice g) := by
  obtain ⟨d,hd,h⟩ := finite_clear_matrix g.val
  refine ⟨d,hd,fun x hx => ?_⟩
  change integralVec (g.val *ᵥ e.u.symm (d • x))
  rw [map_nsmul]
  exact h _ ((e.integers _).mp (by rwa [AddEquiv.apply_symm_apply]))

theorem mem_lattice {x : Fin a → FinRing K} :
    x ∈ e.lattice g ↔ ∃ z,integralVec z ∧ x = e.u (g.inv *ᵥ z) := by
  constructor
  · intro hx
    exact ⟨g.val *ᵥ e.u.symm x,hx,by rw [Matrix.mulVec_mulVec,g.inv_val,
      Matrix.one_mulVec,AddEquiv.apply_symm_apply]⟩
  rintro ⟨z,hz,rfl⟩
  change integralVec (g.val *ᵥ e.u.symm (e.u _))
  rwa [AddEquiv.symm_apply_apply,Matrix.mulVec_mulVec,g.val_inv,Matrix.one_mulVec]

theorem lattice_le (b : FiniteAdelicGL ℚ n) :
    e.lattice g ≤ e.lattice b ↔ b.val * g.inv ∈ (integralMatrixMap ℚ n).range := by
  rw [integralMatrix_iff]
  constructor
  · intro h x hx
    have hh := h ((e.mem_lattice g).mpr ⟨x,hx,rfl⟩)
    change integralVec (b.val *ᵥ e.u.symm (e.u (g.inv *ᵥ x))) at hh
    rwa [AddEquiv.symm_apply_apply,Matrix.mulVec_mulVec] at hh
  intro h y hy
  obtain ⟨z,hz,rfl⟩ := (e.mem_lattice g).mp hy
  change integralVec (b.val *ᵥ e.u.symm (e.u _))
  rw [AddEquiv.symm_apply_apply,Matrix.mulVec_mulVec]
  exact h _ hz

theorem lattice_eq (b : FiniteAdelicGL ℚ n) :
    e.lattice g = e.lattice b ↔ b * g⁻¹ ∈ IntegralFiniteGL ℚ n := by
  rw [le_antisymm_iff,lattice_le,lattice_le]
  rfl

theorem lattice_action (h : FiniteAdelicGL K a) (x : Fin a → FinRing K) :
    x ∈ e.lattice (g * e.action h) ↔ h.val *ᵥ x ∈ e.lattice g := by
  change integralVec ((g.val * e.matrix h.val) *ᵥ e.u.symm x) ↔
    integralVec (g.val *ᵥ e.u.symm (h.val *ᵥ x))
  have he : e.matrix h.val *ᵥ e.u.symm x = e.u.symm (h.val *ᵥ x) := by
    apply e.u.injective
    rw [matrix_apply,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  rw [← Matrix.mulVec_mulVec,he]

end
end Matrices.Prescribed.FinCoords
