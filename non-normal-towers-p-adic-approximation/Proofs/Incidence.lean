module

public import Proofs.Aspherical
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/- Ordinary cellular coboundary on a cover of a mapping torus. At y compare
the two paths x,t and t,x^A with common initial vertex t⁻¹y. -/
@[expose] public noncomputable section

namespace NonNormalTower.Mapping

open Classical FreeAbelianGroup

variable {A : ℕ} {Y : Type}

def differential (α : Motion (Bg A) Y) : ((Y → ℤ) × (Y → ℤ)) →+ (Y → ℤ) where
  toFun c y := c.1 (α (t A)⁻¹ y) + c.2 (α (x A*(t A)⁻¹) y)
    - c.2 (α (t A)⁻¹ y) - ∑ j ∈ Finset.range A, c.1 (α (x A^j) y)
  map_zero' := by ext; simp
  map_add' c d := by
    funext y
    simp only [Prod.fst_add,Prod.snd_add, Pi.add_apply,Finset.sum_add_distrib]
    ring

variable [Finite Y]

def columns (Y : Type) [Finite Y] : FreeAbelianGroup Y ≃+ (Y → ℤ) :=
  (equivFinsupp Y).trans Finsupp.addEquivFunOnFinite

lemma columns_of (u : Y) : columns Y (of u) = Pi.single u 1 := by
  ext y
  change toFinsupp (of u) y = _
  rw [toFinsupp,lift_apply_of,Finsupp.single_apply,Pi.single_apply]
  split_ifs <;> grind

omit [Finite Y] in
lemma move_single (α : Motion (Bg A) Y) (g : Bg A) (u y : Y) :
    Pi.single (M := fun _ => ℤ) u (1:ℤ) (α g y) = Pi.single (M := fun _ => ℤ) (α g⁻¹ u) 1 y := by
  have he : α g y = u ↔ y = α g⁻¹ u := by
    rw [map_inv]; exact (α g).eq_symm_apply.symm
  rw [Pi.single_apply,Pi.single_apply, he]

lemma column_x (α : Motion (Bg A) Y) (u : Y) :
    differential α (Pi.single u 1,0) = columns Y (horizontal α u) := by
  funext y
  rw [horizontal,map_sub,map_sum,Pi.sub_apply,Finset.sum_apply]
  simp only [columns_of,differential,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.zero_apply,
    add_zero,sub_zero]
  rw [move_single,inv_inv]
  simp_rw [move_single,inv_pow]

lemma column_t (α : Motion (Bg A) Y) (u : Y) :
    differential α (0,Pi.single (α (x A*(t A)⁻¹) u) 1) = -(columns Y (vertical α u)) := by
  funext y
  rw [vertical,map_sub,Pi.neg_apply,Pi.sub_apply,neg_sub]
  simp only [columns_of,differential,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.zero_apply,
    zero_add,Finset.sum_const_zero,sub_zero]
  rw [move_single,move_single,inv_inv,← Equiv.Perm.mul_apply, ← map_mul,inv_mul_cancel,
    map_one,Equiv.Perm.one_apply,← Equiv.Perm.mul_apply,← map_mul,← mul_assoc,rel,
    mul_inv_cancel_right]

lemma coordinate_span (V : AddSubgroup (Y → ℤ)) (f : (Y → ℤ) →+ (Y → ℤ))
    (hf : ∀ y, f (Pi.single y 1) ∈ V) (x : Y → ℤ) : f x ∈ V := by
  let := Fintype.ofFinite Y
  have he : x = ∑ y, x y • (Pi.single y 1 : Y → ℤ) := by
    funext y
    rw [Finset.sum_apply]
    simp only [← Pi.single_smul,zsmul_eq_mul,mul_one]
    exact (Fintype.sum_pi_single y x).symm
  rw [he,map_sum]
  exact V.sum_mem fun y _ => by rw [map_zsmul]; exact V.zsmul_mem (hf y) _

lemma columns_range (α : Motion (Bg A) Y) :
    (coboundaries α).map (columns Y).toAddMonoidHom = (differential α).range := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap,coboundaries,AddSubgroup.closure_le]
    rintro _ (⟨y,rfl⟩|⟨y,rfl⟩)
    · exact ⟨-(0,Pi.single (α (x A*(t A)⁻¹) y) 1),by rw [map_neg,column_t,neg_neg]; rfl⟩
    · exact ⟨(Pi.single y 1,0),column_x α y⟩
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    let V := (coboundaries α).map (columns Y).toAddMonoidHom
    have left (y : Y) : differential α (Pi.single y 1,0) ∈ V :=
      ⟨_,AddSubgroup.subset_closure (Or.inr ⟨y,rfl⟩),(column_x α y).symm⟩
    have right (v : Y) : differential α (0,Pi.single v 1) ∈ V := by
      obtain ⟨y,rfl⟩ := (α (x A*(t A)⁻¹)).surjective v
      rw [column_t]
      exact V.neg_mem ⟨_,AddSubgroup.subset_closure (Or.inl ⟨y,rfl⟩),rfl⟩
    rw [show (a,b) = (a,0)+(0,b) by simp,map_add]
    exact V.add_mem
      (coordinate_span V ((differential α).comp (AddMonoidHom.inl _ _)) left a)
      (coordinate_span V ((differential α).comp (AddMonoidHom.inr _ _)) right b)

def incidenceEquiv (α : Motion (Bg A) Y) :
    Cellular α ≃+ ((Y → ℤ) ⧸ (differential α).range) :=
  QuotientAddGroup.congr _ _ (columns Y) (columns_range α)

end NonNormalTower.Mapping
