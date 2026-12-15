module

public import Matrices.PrescribedOrder
public import Matrices.LocalOrderComplete

@[expose] public section

namespace Matrices.Prescribed
noncomputable section

open NumberField Module Polynomial LocalOrder

variable {p : ℚ[X]} [Fact (Irreducible p)]

/-- The order and its index are the ones in the counting statement. -/
theorem rootOrder {k : ℕ} (hm : p.Monic) (hk : p.natDegree = k+1)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p) :
    ∃ P : PowerOrder (𝓞 (AdjoinRoot p)) k,
      algebraMap _ (AdjoinRoot p) P.θ = AdjoinRoot.root p ∧
      P.R.toAddSubgroup.index = orderIndex p := by
  let θ : 𝓞 (AdjoinRoot p) := ⟨_,root_integral hi⟩
  have hh : (minpoly ℤ θ).natDegree = k+1 := by
    have hc := minpoly.isIntegrallyClosed_eq_field_fractions ℚ (AdjoinRoot p) θ.isIntegral
    change minpoly ℚ (AdjoinRoot.root p) = _ at hc
    have hr : minpoly ℚ (AdjoinRoot.root p) = p :=
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hm
    rw [hr] at hc
    rw [← (minpoly.monic θ.isIntegral).natDegree_map (algebraMap ℤ ℚ),← hc,hk]
  have hd : finrank ℤ (𝓞 (AdjoinRoot p)) = k+1 := by
    rw [NumberField.RingOfIntegers.rank,(AdjoinRoot.powerBasis hm.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,hk]
  exact ⟨PowerOrder.ofIntegral θ.isIntegral hh hd,rfl,(field_order_index θ).symm⟩

theorem orderIndex_pos (hm : p.Monic)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p) :
    0 < orderIndex p := by
  have hp := (Fact.out : Irreducible p).natDegree_pos
  obtain ⟨P,_,h⟩ := rootOrder hm (Nat.sub_add_cancel hp).symm hi
  exact h ▸ Nat.pos_of_ne_zero P.full

theorem power_discr (hm : p.Monic)
    (hi : ∃ f : ℤ[X],f.Monic ∧ f.map (Int.castRingHom ℚ) = p) :
    Algebra.discr ℚ (AdjoinRoot.powerBasis hm.ne_zero).basis =
      (orderIndex p : ℚ)^2 * (NumberField.discr (AdjoinRoot p) : ℚ) := by
  have hp := (Fact.out : Irreducible p).natDegree_pos
  obtain ⟨P,hP,h⟩ := rootOrder hm (Nat.sub_add_cancel hp).symm hi
  let b := AdjoinRoot.powerBasis hm.ne_zero
  let e : Fin (p.natDegree-1+1) ≃ Fin b.dim := finCongr (Nat.sub_add_cancel hp)
  have he : b.basis ∘ e = fun i => algebraMap _ (AdjoinRoot p) (P.basis i).val := by
    funext i
    rw [Function.comp_apply,b.basis_eq_pow,P.power,map_pow,hP]
    rfl
  have hd := sublattice_discr P.actual_degree P.basis
  rw [h,← he] at hd
  exact (Algebra.discr_reindex ℚ b.basis e.symm).symm.trans hd

end
end Matrices.Prescribed
