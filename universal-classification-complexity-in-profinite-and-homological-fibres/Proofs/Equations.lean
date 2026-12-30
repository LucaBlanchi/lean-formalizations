module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical

theorem factor {M X Y : Type} [AddCommGroup M] [Module.Injective ℤ M] [AddCommGroup X] [AddCommGroup Y] (p : X →ₗ[ℤ] Y)
    (q : X →ₗ[ℤ] M) (h : ∀ x, p x = 0 → q x = 0) :
    ∃ r : Y →ₗ[ℤ] M, ∀ x, r (p x) = q x := by
  let f := p.rangeRestrict
  have hf : Function.Surjective f := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  let g := q ∘ Function.surjInv hf
  have e (x : X) : g (f x) = q x := by
    have hh := h (Function.surjInv hf (f x) - x) (by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val (Function.surjInv_eq hf (f x))))
    rw [map_sub,sub_eq_zero] at hh
    exact hh
  let a : p.range →ₗ[ℤ] M := {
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
  obtain ⟨r,hr⟩ := Module.Injective.out p.range.subtype (Submodule.subtype_injective _) a
  exact ⟨r,fun x => (hr (f x)).trans (e x)⟩

open Finsupp
variable {M X Y : Type} [AddCommGroup M] [Module.Injective ℤ M]

lemma compact (R : Y → (X →₀ ℤ)) (y : Y → M)
    (h : ∀ S : Finset Y, ∃ f : X → M, ∀ i ∈ S, linearCombination ℤ f (R i) = y i) :
    ∃ f : X → M, ∀ i, linearCombination ℤ f (R i) = y i := by
  let p := linearCombination ℤ R
  let q := linearCombination ℤ y
  have he (x : Y →₀ ℤ) (hx : p x = 0) : q x = 0 := by
    obtain ⟨f,hf⟩ := h x.support
    have hh := congrArg (linearCombination ℤ f) hx
    simp only [p,linearCombination_apply,Finsupp.sum,map_sum,map_zsmul,map_zero] at hh
    simp only [linearCombination_apply,Finsupp.sum] at hf
    unfold q
    rw [linearCombination_apply,Finsupp.sum]
    exact (Finset.sum_congr rfl fun i hi => by rw [hf i hi]).symm.trans hh
  obtain ⟨r,hr⟩ := factor p q he
  let f (x) := r (single x 1)
  have he' : linearCombination ℤ f = r := by
    apply Finsupp.lhom_ext'; intro x; ext; simp [f]
  refine ⟨f,fun i => ?_⟩
  rw [he']
  simpa [p,q] using hr (single i 1)

class Solves (M : Type) [AddCommGroup M] : Prop where
  all : ∀ {X Y : Type} (R : Y → (X →₀ ℤ)) (y : Y → M),
    (∀ S : Finset Y, ∃ f : X → M, ∀ i ∈ S, linearCombination ℤ f (R i) = y i) →
    ∃ f : X → M, ∀ i, linearCombination ℤ f (R i) = y i

instance (priority := 900) solves_injective : Solves M := ⟨compact⟩

end ProfiniteFibres.Ordinary
