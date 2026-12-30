module

public import Proofs.FibreTower

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter SemidirectProduct ProfiniteFibres.Dilation
variable {A B : Type} [CommGroup A] [Group B] (α : B →* MulAut A)

def slice {U : Subgroup A} (h : Uniform U) (V : Subgroup B) : Subgroup (Ext α) where
  carrier := {x | x.left ∈ U ∧ x.right ∈ V}
  one_mem' := ⟨U.one_mem,V.one_mem⟩
  mul_mem' {x _y} hx hy := ⟨U.mul_mem hx.1 (h (α x.right) _ hy.1),V.mul_mem hx.2 hy.2⟩
  inv_mem' {x} hx := ⟨h (α x.right⁻¹) _ (U.inv_mem hx.1),V.inv_mem hx.2⟩

lemma slice_finite {U : Subgroup A} (h : Uniform U) (V : Subgroup B)
    [U.FiniteIndex] [V.FiniteIndex] : (slice α h V).FiniteIndex := by
  let f : (A ⧸ U) × (B ⧸ V) → Ext α ⧸ slice α h V :=
    fun p => QuotientGroup.mk ⟨p.1.out,p.2.out⟩
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective f
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  let a : A ⧸ U := QuotientGroup.mk g.left
  let b : B ⧸ V := QuotientGroup.mk g.right
  refine ⟨(a,b),QuotientGroup.eq.mpr ⟨?_,?_⟩⟩
  · change α b.out⁻¹ a.out⁻¹ * α b.out⁻¹ g.left ∈ U
    rw [← map_mul]
    exact h _ _ (QuotientGroup.eq.mp (show QuotientGroup.mk a.out = QuotientGroup.mk g.left
      from Quotient.out_eq _))
  exact QuotientGroup.eq.mp (show QuotientGroup.mk b.out = QuotientGroup.mk g.right
    from Quotient.out_eq _)

lemma slice_farber {U : ℕ → Subgroup A} {V : ℕ → Subgroup B} (h : ∀ i, Uniform (U i))
    (hU : Farber U) (hV : Farber V) : Farber (fun i => slice α (h i) (V i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply top_unique
    exact fun _ _ => ⟨by rw [hU.1]; trivial, by rw [hV.1]; trivial⟩
  · exact fun _ _ hij _ hx => ⟨hU.2.1 hij hx.1,hV.2.1 hij hx.2⟩
  · intro i
    have := hU.2.2.1 i
    have := hV.2.2.1 i
    exact slice_finite _ _ _
  intro x hx
  by_cases hr : x.right = 1
  · obtain ⟨n,hn⟩ := hU.2.2.2 x.left (fun h => hx (SemidirectProduct.ext h hr))
    refine ⟨n,?_⟩
    intro m hm g hg
    have e : (g*x*g⁻¹).left = α g.right x.left := by
      rw [fibre_identity hr,conjugate_inl,left_inl]; rfl
    have he := hg.1
    rw [e] at he
    apply hn m hm 1
    simpa using h m (α g.right).symm _ he
  obtain ⟨n,hn⟩ := hV.2.2.2 _ hr
  exact ⟨n,fun m hm g hg => hn m hm g.right hg.2⟩

end ProfiniteFibres.Tower
