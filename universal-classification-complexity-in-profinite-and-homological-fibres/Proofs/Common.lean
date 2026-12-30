module

public import Proofs.FiniteDiagrams
public import Proofs.Relative

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical
open CategoryTheory Bounded
variable {G H I D P A : Type} [Group G] [Group H] [Group D] [Group P] [CommGroup A]

def Common (e : Hat G ≅ Hat H) (U : I → Subgroup H) :=
  ∃ (R : Type) (_ : Group R) (p : G →* R) (p' : H →* R) (V : I → Subgroup R),
    IsometricComparison p ∧ IsometricComparison p' ∧ Relative p ∧ Relative p' ∧
    ∀ i, (V i).FiniteIndex ∧ ((V i).comap p).FiniteIndex ∧ (U i = (V i).comap p') ∧
      ∀ g, Matched e (U i) g ↔ g ∈ (V i).comap p

theorem compare_right (α : P →* MulAut A) {p : Ext α →* D}
    (h : Function.Surjective p) (hker : ∀ g, p g = 1 → g.right = 1) :
    IsometricComparison p := by
  apply Bounded.abelian h
  intro x y
  have hx := hker _ x.property
  have hy := hker _ y.property
  apply Subtype.ext
  apply SemidirectProduct.ext <;> simp [hx,hy,mul_comm]

lemma common_of_change (α β : P →* MulAut A) (e : Hat (Ext α) ≅ Hat (Ext β))
    (U : I → Subgroup (Ext β)) [∀ i, (U i).FiniteIndex] (b : P ≃* P)
    (hb : ∀ i, (∀ g, Matched e (U i) g ↔ change α β b g ∈ U i) ∧
          ∀ g h, change α β b (g*h) * (change α β b g * change α β b h)⁻¹ ∈ (U i).normalCore) :
    Common e U := by
  let r : Ext β →* P := SemidirectProduct.rightHom
  let N := r.ker ⊓ ⨅ i, (U i).normalCore
  have : N.Normal := ⟨fun x hx z => ⟨Subgroup.Normal.conj_mem (inferInstance : r.ker.Normal) _ hx.1 _,
    Subgroup.mem_iInf.mpr fun i => Subgroup.Normal.conj_mem
      (inferInstance : (U i).normalCore.Normal) _ (Subgroup.mem_iInf.mp hx.2 i) z⟩⟩
  let p' := QuotientGroup.mk' N
  have hp' : Function.Surjective p' := QuotientGroup.mk_surjective
  have hk : p'.ker = N := QuotientGroup.ker_mk' _
  have hn (g) (hg : p' g = 1) : g.right = 1 :=
    (show g ∈ N from hk ▸ (show g ∈ p'.ker from hg)).1
  let p : Ext α →* Ext β ⧸ N := {
    toFun := p' ∘ change α β b
    map_one' := by simp [change]
    map_mul' := by
      intro g h
      simp only [Function.comp_apply,← map_mul]
      apply mul_inv_eq_one.mp
      rw [← map_inv,← map_mul]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨by simp [change,r],Subgroup.mem_iInf.mpr fun i => (hb i).2 g h⟩ }
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨z,rfl⟩ := hp' x
    exact ⟨change β α b.symm z,congrArg p' (by simp [change])⟩
  have ha := compare_right α hp (fun g hg => b.injective ((hn _ hg).trans (map_one b).symm))
  have hc := compare_right β hp' hn
  refine ⟨_,inferInstance,p,p',fun i => (U i).map p',ha,hc,relative ha,relative hc,?_⟩
  intro i
  have he : (U i) = ((U i).map p').comap p' :=
    (Subgroup.comap_map_eq_self (by
      rw [hk]
      exact fun _ hx => (U i).normalCore_le (Subgroup.mem_iInf.mp hx.2 i))).symm
  have hi : ((U i).map p').FiniteIndex := by exact Subgroup.FiniteIndex.map_of_surjective _ hp'
  refine ⟨hi,inferInstance,he,fun g => ((hb i).1 g).trans ?_⟩
  exact (Set.ext_iff.mp (congrArg (fun S : Subgroup (Ext β) => (S : Set (Ext β))) he)) _

end ProfiniteFibres.Dilation
