module

public import Proofs.Transversal

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter SemidirectProduct CategoryTheory ProfiniteFibres.Dilation Bounded
variable {A B D : Type} [CommGroup A] [Group B] [Group D]
def ProductTransfer (α : B →* MulAut A) :=
  ∀ (U U' : Subgroup A) [U'.FiniteIndex] (h : Uniform U) (h' : Uniform U')
    (V V' : Subgroup B) [V'.FiniteIndex], U' ≤ U → V' ≤ V →
    (∃ R, Reps U' U R) ∧ (∃ S, Reps V' V S) ∧
    ∀ R S, Reps U' U R → Reps V' V S →
      ∃ T, Reps (slice α h' V') (slice α h V) T ∧
        ∀ f, transfer T (pull (rightHom (φ:=α)) f) =
          R.card • pull (rightHom (φ:=α)) (transfer S f)

open Finset
open scoped Pointwise

def pack (α : B →* MulAut A) : A × B ↪ Ext α :=
  ⟨fun x => ⟨x.1,x.2⟩,fun _x _y h =>
    Prod.ext (congrArg SemidirectProduct.left h) (congrArg SemidirectProduct.right h)⟩

lemma product_transfer (α : B →* MulAut A) : ProductTransfer α := by
  intro U U' _ h h' V V' _ _ _
  refine ⟨reps U' U,reps V' V,?_⟩
  intro R S hr hs
  refine ⟨(R ×ˢ S).map (pack α),⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_map.mp hx
    exact ⟨hr.1 _ (mem_product.mp hm).1,hs.1 _ (mem_product.mp hm).2⟩
  · intro x hx
    obtain ⟨b,hb,hb'⟩ := hs.2.1 _ hx.2
    let u := α (x.right*b⁻¹)
    obtain ⟨a,ha,ha'⟩ := hr.2.1 _ (h u.symm _ hx.1)
    refine ⟨pack α (a,b),mem_map.mpr ⟨_,mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_,hb'⟩
    change x.left * α x.right (α b⁻¹ a⁻¹) ∈ U'
    have he := h' u _ ha'
    rw [map_mul,MulEquiv.apply_symm_apply] at he
    unfold u at he
    rw [map_mul,MulAut.mul_apply] at he
    exact he
  · intro x hx y hy he
    obtain ⟨⟨a,b⟩,hm,rfl⟩ := mem_map.mp hx
    obtain ⟨⟨c,d⟩,hn,rfl⟩ := mem_map.mp hy
    have e : b = d := hs.2.2 _ (mem_product.mp hm).2 _ (mem_product.mp hn).2 he.2
    subst d
    have he' : a * α b (α b⁻¹ c⁻¹) ∈ U' := he.1
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply] at he'
    rw [hr.2.2 a (mem_product.mp hm).1 c (mem_product.mp hn).1 he']
  intro f
  funext l
  change transfer _ _ l = R.card • transfer S f (l.map (rightHom (φ:=α)))
  unfold transfer
  rw [sum_map,sum_product]
  simp only [pull_mul]
  change (∑ _a ∈ R, ∑ b ∈ S, pull (b * ·) f (l.map (rightHom (φ:=α)))) = _
  rw [sum_const]

end ProfiniteFibres.Tower
