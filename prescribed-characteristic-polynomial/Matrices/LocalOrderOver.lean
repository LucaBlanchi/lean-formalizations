module

public import Matrices.LocalOrderDual

@[expose] public section

namespace Matrices.LocalOrder

open Module Finset

/-- Count stable overlattices without choosing a duality on the ambient rational space. -/
theorem stable_over_count {p d j a : ℕ} (hp : p.Prime) {S A : Type}
    [AddCommGroup S] [AddCommGroup A] [IsAddTorsionFree A] (b : Basis (Fin d) ℤ S) (c : Basis (Fin d) ℤ A)
    (f : S →ₗ[ℤ] A) (hf : Function.Injective f) (hi : f.range.toAddSubgroup.index ≠ 0)
    {u : S →ₗ[ℤ] S} {v : A →ₗ[ℤ] A} (hc : ∀ x,f (u x) = v (f x))
    {w : Fin a → Dual ℤ S} (hw : Generates u.dualMap.toAddMonoidHom w)
    (s : Finset (Submodule ℤ A)) (hs : ∀ H ∈ s,f.range ≤ H)
    (hv : ∀ H ∈ s,∀ x ∈ H,v x ∈ H)
    (he : ∀ H ∈ s,f.range.toAddSubgroup.relIndex H.toAddSubgroup = p^j) :
    s.card ≤ (j+1)^d * (2^d * p^(a*j)) := by
  classical
  let : Module.Free ℤ A := Module.Free.of_basis c
  let : Module.Finite ℤ A := Module.Finite.of_basis c
  let : f.range.toAddSubgroup.FiniteIndex := ⟨hi⟩
  have hd (H : s) : finrank ℤ H.val = d := by
    let : H.val.toAddSubgroup.FiniteIndex :=
      AddSubgroup.finiteIndex_of_le (H := f.range.toAddSubgroup) (hs H H.property)
    exact H.val.toAddSubgroup.finrank_eq_of_finiteIndex.trans (by
      rw [finrank_eq_card_basis c,Fintype.card_fin])
  let B (H : s) := Module.finBasisOfFinrankEq ℤ H.val (hd H)
  let z (H : s) := dualSubgroup f (hs H H.property)
  have hz : Function.Injective z := by
    intro H J e
    apply Subtype.ext
    apply le_antisymm
    · exact dual_inclusion (B J) (hs H H.property) (hs J J.property) hi e.ge
    · exact dual_inclusion (B H) (hs J J.property) (hs H H.property) hi e.le
  have ht : (univ.image z).card = s.card := by rw [card_image_of_injective _ hz]; simp
  rw [← ht]
  apply stable_count hp b.dualBasis hw
  · intro K hK
    obtain ⟨H,_,rfl⟩ := mem_image.mp hK
    exact dual_stable (hs H H.property) hc (hv H H.property)
  · intro K hK
    obtain ⟨H,_,rfl⟩ := mem_image.mp hK
    have hh := he H H.property
    exact (dualIndex b (B H) f hf (hs H H.property) (hh.symm ▸ pow_ne_zero j hp.ne_zero)).trans hh

end Matrices.LocalOrder
