module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Matrices.Quartic
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def Opposite (u a : K) := a = u ∨ a = -u
def D4Orbit (u w : K) : Prop :=
  ∀ a b, (∃ g : Gal(K/ℚ), g u = a ∧ g w = b) ↔
    (Opposite u a ∧ Opposite w b) ∨ (Opposite w a ∧ Opposite u b)

omit [CharZero K] in
theorem opposite_square {u a : K} : Opposite u a ↔ a^2 = u^2 :=
  sq_eq_sq_iff_eq_or_eq_neg.symm

theorem flip_product {x y : K}
    (hx : ∃ g : Gal(K/ℚ), g x = -x)
    (hy : ∀ g : Gal(K/ℚ), Opposite y (g y))
    (hz : ∃ g : Gal(K/ℚ), g (x*y) ≠ x*y)
    (hs : ∀ g : Gal(K/ℚ), Opposite x (g x)) :
    ∃ g : Gal(K/ℚ), g x = -x ∧ g y = y := by
  obtain ⟨g,hg⟩ := hx
  obtain ⟨f,hf⟩ := hz
  rcases hy g with gy|gy
  · exact ⟨g,hg,gy⟩
  rcases hs f with fx|fx <;> rcases hy f with fy|fy
  · exact (hf (by rw [map_mul,fx,fy])).elim
  · exact ⟨g*f,by simp [fx,hg],by simp [fy,gy]⟩
  · exact ⟨f,fx,fy⟩
  · exact (hf (by rw [map_mul,fx,fy,neg_mul_neg])).elim

theorem reflected {u w : K} (τ : Gal(K/ℚ))
    (ht : Opposite w (τ u)) (hs : Opposite u (τ w))
    (g : Gal(K/ℚ)) (hu : g u = u) (hw : g w = -w) :
    ∃ f : Gal(K/ℚ), f u = -u ∧ f w = w := by
  refine ⟨τ⁻¹*g*τ,?_,?_⟩
  · suffices g (τ u) = -(τ u) by
      change τ.symm (g (τ u)) = _
      rw [this,map_neg,AlgEquiv.symm_apply_apply]
    rcases ht with ht|ht <;> simp [ht,hw]
  · suffices g (τ w) = τ w by
      change τ.symm (g (τ w)) = _
      rw [this,AlgEquiv.symm_apply_apply]
    rcases hs with hs|hs <;> simp [hs,hu]

theorem signed_pairs {u w : K}
    (hu : ∃ f : Gal(K/ℚ), f u = -u ∧ f w = w)
    (hw : ∃ g : Gal(K/ℚ), g u = u ∧ g w = -w)
    {a b : K} (ha : Opposite u a) (hb : Opposite w b) :
    ∃ g : Gal(K/ℚ), g u = a ∧ g w = b := by
  obtain ⟨f,hf,hf'⟩ := hu
  obtain ⟨g,hg,hg'⟩ := hw
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact ⟨1,rfl,rfl⟩
  · exact ⟨g,hg,hg'⟩
  · exact ⟨f,hf,hf'⟩
  · exact ⟨f*g,by simp [hg,hf],by simp [hg',hf']⟩

theorem d4_of_flip {u w : K} (hu : u ≠ 0)
    (he : ∀ g : Gal(K/ℚ), g (u^2+w^2) = u^2+w^2)
    (hp : ∀ g : Gal(K/ℚ), Opposite (u*w) (g (u*w)))
    (hs : ∃ g : Gal(K/ℚ), g (u*w) = -(u*w))
    (hz : ∃ g : Gal(K/ℚ), g (u*w*(u^2-w^2)) ≠ u*w*(u^2-w^2))
    (hd : ∀ g : Gal(K/ℚ), Opposite (u^2-w^2) (g (u^2-w^2)))
    (ht : ∃ g : Gal(K/ℚ), g (u^2-w^2) ≠ u^2-w^2) :
    D4Orbit u w := by
  have act (g : Gal(K/ℚ)) (h : g (u^2-w^2) = u^2-w^2) :
      Opposite u (g u) ∧ Opposite w (g w) := by
    have hh := he g
    simp only [map_sub,map_add,map_pow] at h hh
    constructor <;> rw [opposite_square] <;> apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    · linear_combination hh + h
    · linear_combination hh - h
  have swap (g : Gal(K/ℚ)) (h : g (u^2-w^2) = -(u^2-w^2)) :
      Opposite w (g u) ∧ Opposite u (g w) := by
    have hh := he g
    simp only [map_sub,map_add,map_pow] at h hh
    constructor <;> rw [opposite_square] <;> apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    · linear_combination hh + h
    · linear_combination hh - h
  obtain ⟨τ,hτ⟩ := ht
  obtain ⟨h₁,h₂⟩ := swap τ ((hd τ).resolve_left hτ)
  obtain ⟨f,hf,hf'⟩ := flip_product hs hd hz hp
  have hj : (∃ g : Gal(K/ℚ), g u = -u ∧ g w = w) ∧
      (∃ g : Gal(K/ℚ), g u = u ∧ g w = -w) := by
    rw [map_mul] at hf
    rcases (act f hf').1 with h|h
    · have h' : f w = -w := mul_left_cancel₀ hu (by rw [mul_neg,← hf,h])
      exact ⟨reflected τ h₁ h₂ f h h',f,h,h'⟩
    · have h' : f w = w := mul_right_cancel₀ (neg_ne_zero.mpr hu) (by
        rw [mul_comm _ (-u),mul_comm w,neg_mul u w,← hf,h])
      obtain ⟨g,hg,hg'⟩ := reflected τ h₂ h₁ f h' h
      exact ⟨⟨f,h,h'⟩,g,hg',hg⟩
  intro a b
  constructor
  · rintro ⟨g,rfl,rfl⟩
    exact (hd g).imp (act g) (swap g)
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · exact signed_pairs hj.1 hj.2 ha hb
    · have ha' : Opposite u (τ.symm a) := by
        rw [opposite_square]
        apply τ.injective
        rw [map_pow,AlgEquiv.apply_symm_apply,map_pow,opposite_square.mp ha,opposite_square.mp h₁]
      have hb' : Opposite w (τ.symm b) := by
        rw [opposite_square]
        apply τ.injective
        rw [map_pow,AlgEquiv.apply_symm_apply,map_pow,opposite_square.mp hb,opposite_square.mp h₂]
      obtain ⟨g,hg,hg'⟩ := signed_pairs hj.1 hj.2 ha' hb'
      exact ⟨τ*g,by simp [hg],by simp [hg']⟩

end
end Matrices.Quartic
