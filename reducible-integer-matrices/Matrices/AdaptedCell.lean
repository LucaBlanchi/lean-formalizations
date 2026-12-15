module

public import Matrices.ExactCell
public import Matrices.FiberCoset
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section


namespace Matrices
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Submodule ℝ E} [P.HasOrthogonalProjection] {Γ : AddSubgroup E}

/-- A fundamental cell splits over the projected lattice even when
the lattice itself is not an orthogonal direct sum. -/
theorem adapted_cell {s : Set P} {t : Set Pᗮ} (hs : ExactCell (sectionGroup Γ P) s)
    (ht : ExactCell (Γ.map Pᗮ.orthogonalProjectionOnto.toLinearMap.toAddMonoidHom) t) :
    ExactCell Γ {x | P.orthogonalProjectionOnto x ∈ s ∧ Pᗮ.orthogonalProjectionOnto x ∈ t} := by
  let p := P.orthogonalProjectionOnto
  let q := Pᗮ.orthogonalProjectionOnto
  have hk (x : E) : q x = 0 ↔ x ∈ P := by
    simp only [q, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
  intro x
  obtain ⟨⟨b, y, hy, he⟩, hb, hub⟩ := ht (q x)
  change q y = b at he
  subst b
  change q y + q x ∈ t at hb
  obtain ⟨a, ha, hua⟩ := hs (p (y + x))
  refine ⟨⟨(a.val : E) + y, Γ.add_mem a.property hy⟩, ?_, ?_⟩
  · change p ((a.val : E) + y + x) ∈ s ∧ q ((a.val : E) + y + x) ∈ t
    rw [add_assoc, map_add p, map_add q, (hk _).mpr a.val.property, zero_add, map_add q]
    rw [show p (a.val : E) = a.val from P.orthogonalProjectionOnto_mem_subspace_eq_self _]
    exact ⟨ha,hb⟩
  intro z hz
  change p (z.val + x) ∈ s ∧ q (z.val + x) ∈ t at hz
  have heq : q z.val = q y := congrArg Subtype.val
    (hub ⟨q z.val,z.val,z.property,rfl⟩ (by change q z.val + q x ∈ t; rw [← map_add q]; exact hz.2))
  have hm := (hk (z.val - y)).mp (by rw [map_sub, heq, sub_self])
  let a' : sectionGroup Γ P := ⟨⟨z.val - y, hm⟩, Γ.sub_mem z.property hy⟩
  have he' : p (z.val - y) = a'.val := P.orthogonalProjectionOnto_mem_subspace_eq_self a'.val
  have haa : a' = a := hua a' (by
    change a'.val + p (y + x) ∈ s
    rw [← he', ← map_add, ← add_assoc, sub_add_cancel]
    exact hz.1)
  apply Subtype.ext
  change z.val = (a.val : E) + y
  rw [← haa]
  exact (sub_add_cancel _ _).symm
end Matrices
