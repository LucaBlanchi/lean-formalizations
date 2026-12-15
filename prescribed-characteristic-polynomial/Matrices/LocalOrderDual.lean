module

public import Matrices.LocalOrderDualIndex

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open LinearMap Module

variable {S A : Type} [AddCommGroup S] [AddCommGroup A] {d : ℕ}

def liftInto (f : S →ₗ[ℤ] A) {H : Submodule ℤ A} (h : f.range ≤ H) : S →ₗ[ℤ] H :=
  f.codRestrict H fun x => h ⟨x,rfl⟩

def dualSubgroup (f : S →ₗ[ℤ] A) {H : Submodule ℤ A} (h : f.range ≤ H) :
    AddSubgroup (Dual ℤ S) := (liftInto f h).dualMap.range.toAddSubgroup

theorem dualIndex (b : Basis (Fin d) ℤ S) {H : Submodule ℤ A} (c : Basis (Fin d) ℤ H)
    (f : S →ₗ[ℤ] A) (hf : Function.Injective f) (h : f.range ≤ H)
    (hi : f.range.toAddSubgroup.relIndex H.toAddSubgroup ≠ 0) :
    (dualSubgroup f h).index = f.range.toAddSubgroup.relIndex H.toAddSubgroup := by
  have he : (liftInto f h).range.toAddSubgroup =
      f.range.toAddSubgroup.addSubgroupOf H.toAddSubgroup := by
    ext x
    change (∃ y,liftInto f h y = x) ↔ (∃ y,f y = x.val)
    exact exists_congr fun y => Subtype.ext_iff
  unfold dualSubgroup
  rw [AddSubgroup.relIndex,← he]
  exact dual_range_index b c _ (fun x y h => hf (congrArg Subtype.val h)) (he ▸ hi)

theorem dual_inclusion [IsAddTorsionFree A] {f : S →ₗ[ℤ] A} {H J : Submodule ℤ A}
    (c : Basis (Fin d) ℤ J) (h : f.range ≤ H) (k : f.range ≤ J)
    (hi : f.range.toAddSubgroup.index ≠ 0)
    (he : dualSubgroup f k ≤ dualSubgroup f h) : H ≤ J := by
  intro x hx
  let n := f.range.toAddSubgroup.index
  obtain ⟨y,hy⟩ : ∃ y,f y = n • x := f.range.toAddSubgroup.nsmul_index_mem x
  have hd (i : Fin d) : ∃ z : ℤ,c.repr (liftInto f k y) i = (n:ℤ)*z := by
    obtain ⟨v,hv⟩ := he (show (liftInto f k).dualMap (c.coord i) ∈ dualSubgroup f k
      from ⟨c.coord i,rfl⟩)
    have hh : v (liftInto f h y) = c.repr (liftInto f k y) i := DFunLike.congr_fun hv y
    have hg : liftInto f h y = n • (⟨x,hx⟩ : H) := Subtype.ext hy
    refine ⟨v ⟨x,hx⟩,?_⟩
    rw [← hh,hg,map_nsmul,nsmul_eq_mul]
  choose z hz using hd
  let w := ∑ i,z i • c i
  have hw : (n:ℤ) • w = liftInto f k y := by
    unfold w
    rw [Finset.smul_sum]
    simp only [smul_smul,← hz,Basis.sum_repr]
  rw [natCast_zsmul] at hw
  have hw' : n • (w.val) = f y := congrArg Subtype.val hw
  exact (nsmul_right_injective hi (hw'.trans hy)) ▸ w.property

theorem dual_stable {f : S →ₗ[ℤ] A} {H : Submodule ℤ A} (h : f.range ≤ H)
    {u : S →ₗ[ℤ] S} {v : A →ₗ[ℤ] A} (hc : ∀ x,f (u x) = v (f x))
    (hv : ∀ x ∈ H,v x ∈ H) :
    dualSubgroup f h ≤ (dualSubgroup f h).comap u.dualMap.toAddMonoidHom := by
  rintro _ ⟨ψ,rfl⟩
  let g : H →ₗ[ℤ] H := v.restrict (fun {x} hx => hv x hx)
  refine ⟨ψ.comp g,?_⟩
  ext x
  exact congrArg ψ (show g (liftInto f h x) = liftInto f h (u x) from Subtype.ext (hc x).symm)

end
end Matrices.LocalOrder
