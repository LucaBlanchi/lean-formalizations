module

public import Proofs.Actions
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
variable {Q : Type} [Group Q] {A B : Act Q}
open Finset

lemma Indec.fixed (h : A.Indec) {f : A →* A} (hf : A.Respects A f)
    (hn : ¬ Function.Injective f) {x : A} (hx : f x = x) : x = 1 := by
  obtain ⟨n,_,e⟩ := h.fitting hf hn
  exact (Function.iterate_fixed hx n).symm.trans (e x)

lemma Respects.mul {f g : A →* B} (hf : A.Respects B f) (hg : A.Respects B g) :
    A.Respects B (f*g : A →* B) := by
  intro q x
  rw [MonoidHom.mul_apply, hf,hg,MonoidHom.mul_apply,map_mul]

lemma Indec.pair (h : A.Indec) {f g : A →* A} (hf : A.Respects A f)
    (hg : A.Respects A g) (ht : Function.Injective (f*g : A →* A)) :
    Function.Injective f ∨ Function.Injective g := by
  by_cases hn : Function.Injective f
  · exact Or.inl hn
  right
  let e := MulEquiv.ofBijective (f*g : A →* A) ⟨ht,Finite.injective_iff_surjective.mp ht⟩
  have he : A.Respects A e := hf.mul hg
  have hp : A.Respects A (e.symm.toMonoidHom.comp f) := he.symm.comp hf
  have hz : ¬Function.Injective (e.symm.toMonoidHom.comp f) := by
    intro hi
    exact hn fun _ _ hxy => hi (congrArg e.symm hxy)
  intro x y heq
  have hx : g (x/y) = 1 := by rw [map_div,heq,div_self']
  apply div_eq_one.mp
  apply h.fixed hp hz
  change e.symm (f (x/y)) = x/y
  apply e.injective
  rw [e.apply_symm_apply]
  change f (x/y) = f (x/y) * g (x/y)
  rw [hx,mul_one]

lemma Respects.prod {ι : Type} (f : ι → A →* B) (hf : ∀ i, A.Respects B (f i))
    (s : Finset ι) : A.Respects B (∏ i ∈ s, f i : A →* B) := by
  intro q x
  simp only [MonoidHom.finsetProd_apply,map_prod]
  exact prod_congr rfl fun i _ => hf i q x

/-- The nonunits in the endomorphism ring of a finite indecomposable form
an additive subgroup. We only need the finite-sum criterion. -/
theorem Indec.factor (h : A.Indec) {ι : Type} (f : ι → A →* A)
    (hf : ∀ i, A.Respects A (f i)) (s : Finset ι)
    (ht : Function.Injective (∏ i ∈ s, f i : A →* A)) :
    ∃ i ∈ s, Function.Injective (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,y,hne⟩ := h.1.exists_pair_ne
    rw [prod_empty] at ht
    exact False.elim (hne (ht (show (1 : A →* A) x = 1 from rfl)))
  | insert i s hi ih =>
    rw [prod_insert hi] at ht
    rcases h.pair (hf i) (Respects.prod f hf s) ht with e|e
    · exact ⟨i,mem_insert_self ..,e⟩
    obtain ⟨j,hj,hf⟩ := ih e
    exact ⟨j,mem_insert_of_mem hj,hf⟩

end TwoProfiles.Tests.Act
