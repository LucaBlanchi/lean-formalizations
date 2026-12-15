module

public import Matrices.LocalOrderCut
public import Matrices.LocalOrderGenerators

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

/-- Only the p-part of the determinant of f enters a local count, even
when f is represented by an integral matrix with other prime factors. -/
theorem local_over_count {p d D i a z : ℕ} (hp : p.Prime) {S A : Type}
    [AddCommGroup S] [AddCommGroup A] [IsAddTorsionFree A]
    (b : Basis (Fin d) ℤ S) (c : Basis (Fin d) ℤ A)
    (f : S →ₗ[ℤ] A) (hf : Function.Injective f)
    (hi : f.range.toAddSubgroup.index = p^D*z) (hz : Nat.Coprime p z)
    (hz0 : z ≠ 0) (hd : i ≤ D)
    {u : S →ₗ[ℤ] S} {v : A →ₗ[ℤ] A} (hc : ∀ x,f (u x) = v (f x))
    {w : Fin a → Dual ℤ S} (hw : Generates u.dualMap.toAddMonoidHom w)
    (s : Finset (Submodule ℤ A)) (hs : ∀ H ∈ s,f.range ≤ H)
    (hv : ∀ H ∈ s,∀ x ∈ H,v x ∈ H) (he : ∀ H ∈ s,H.toAddSubgroup.index = p^i) :
    s.card ≤ (D-i+1)^d * (2^d * p^(a*(D-i))) := by
  classical
  let : Module.Free ℤ A := Module.Free.of_basis c
  let : Module.Finite ℤ A := Module.Finite.of_basis c
  let φ (H : Submodule ℤ A) := cut f.range H (p^D)
  have hz' (H) (h : H ∈ s) : Nat.Coprime H.toAddSubgroup.index z := by
    rw [he H h]
    exact hz.pow_left _
  have hx : Set.InjOn φ (s : Set (Submodule ℤ A)) := by
    intro H h J j hj
    exact le_antisymm (cut_reflect hi (hz' J j) hj.le) (cut_reflect hi (hz' H h) hj.ge)
  have hn : ∀ x ∈ f.range,v x ∈ f.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨u x,hc x⟩
  rw [← card_image_of_injOn hx]
  have hi0 : f.range.toAddSubgroup.index ≠ 0 := by
    rw [hi]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hz0
  apply stable_over_count hp b c f hf hi0 hc hw
  · intro K hK
    obtain ⟨H,h,rfl⟩ := mem_image.mp hK
    exact le_cut (hs H h) _
  · intro K hK
    obtain ⟨H,h,rfl⟩ := mem_image.mp hK
    exact cut_stable hn (hv H h) _
  · intro K hK
    obtain ⟨H,h,rfl⟩ := mem_image.mp hK
    apply cut_relIndex (hs H h) (hz.pow_left D) (pow_dvd_pow p (Nat.sub_le D i))
    have ht := AddSubgroup.relIndex_mul_index (H := f.range.toAddSubgroup)
      (K := H.toAddSubgroup) (hs H h)
    rw [he H h,hi] at ht
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos i)
    rw [ht,mul_right_comm,← pow_add,Nat.sub_add_cancel hd]

end
end Matrices.LocalOrder
