module

public import Proofs.Mass

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
variable {G X : Type} [AddCommGroup X] [Module ℝ X]

lemma extend (p : X →ₗ[ℝ] C G ℝ) (q : X →ₗ[ℝ] ℝ) (h : ∀ x, q x ≤ mass (p x)) :
    ∃ L : C G ℝ →ₗ[ℝ] ℝ, (∀ x, L (p x) = q x) ∧ ∀ x, |L x| ≤ mass x := by
  let f := p.rangeRestrict
  have hf : Function.Surjective f := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  let g := q ∘ Function.surjInv hf
  have e (x : X) : g (f x) = q x := by
    have hh := congrArg Subtype.val (Function.surjInv_eq hf (f x))
    have h₁ := h (Function.surjInv hf (f x) - x)
    have h₂ := h (x - Function.surjInv hf (f x))
    change p _ = p x at hh
    rw [map_sub,map_sub,hh,sub_self,mass_zero,sub_nonpos] at h₁ h₂
    exact le_antisymm h₁ h₂
  let a : p.range →ₗ[ℝ] ℝ := {
    toFun := g
    map_add' := by
      intro x y
      obtain ⟨x,rfl⟩ := hf x
      obtain ⟨y,rfl⟩ := hf y
      rw [← map_add,e,e,e,map_add]
    map_smul' := by
      intro n x
      obtain ⟨x,rfl⟩ := hf x
      rw [← map_smul,e,e,map_smul]; rfl }
  have ha (x : p.range) : a x ≤ mass x.val := by
    obtain ⟨x,rfl⟩ := hf x
    exact (e x).le.trans (h x)
  obtain ⟨L,hL,hb⟩ := exists_extension_of_le_sublinear ⟨p.range,a⟩ mass mass_hom mass_add ha
  refine ⟨L,fun x => (hL (f x)).trans (e x),?_⟩
  intro x
  have he := hb (-x)
  rw [map_neg,mass_neg,neg_le] at he
  exact abs_le.mpr ⟨he,hb _⟩

variable [Group G] {n : ℕ} {c : ℝ} {z : C G ℝ}

lemma functional (hc : 0 ≤ c) (h : ∀ y, c ≤ mass (z + bd ℝ (n+1) y)) :
    ∃ L : C G ℝ →ₗ[ℝ] ℝ, L z = c ∧ (∀ y, L (bd ℝ (n+1) y) = 0) ∧
      ∀ x, |L x| ≤ mass x := by
  let p : ℝ × C G ℝ →ₗ[ℝ] C G ℝ :=
    (LinearMap.toSpanSingleton ℝ _ z).coprod (bd ℝ (n+1))
  let q : ℝ × C G ℝ →ₗ[ℝ] ℝ := (LinearMap.toSpanSingleton ℝ _ c).coprod 0
  have he : ∀ x, q x ≤ mass (p x) := by
    rintro ⟨t,y⟩
    simp only [p,q,LinearMap.coprod_apply,LinearMap.toSpanSingleton_apply,
      LinearMap.zero_apply,add_zero,smul_eq_mul]
    by_cases ht : 0 < t
    · have e := mul_le_mul_of_nonneg_left (h (t⁻¹ • y)) ht.le
      rw [← mass_hom t ht,smul_add,map_smul,smul_inv_smul₀ ht.ne'] at e
      exact e
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) hc).trans (mass_nonneg _)
  obtain ⟨L,hL,hb⟩ := extend p q he
  exact ⟨L,by simpa [p,q] using hL (1,0),fun y => by simpa [p,q] using hL (0,y),hb⟩

end Chains
end ProfiniteFibres.Ordinary
