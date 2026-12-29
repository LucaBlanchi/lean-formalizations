module

public import Proofs.Universal
public import Proofs.Integral
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open Module
namespace Absolute

theorem ker_le (K : Type v) [Field K] (X : SSet.{u}) (d : ℕ) :
    (kronecker K X d).ker ≤ coboundaries K X d := by
  intro a ha
  have hc : cycles K (⊥ : X.Subcomplex) d ≤ (Finsupp.linearCombination K a.val).ker := by
    intro c h
    let x : homology K (⊥ : X.Subcomplex) d := ⟨_, Submodule.mem_map.mpr ⟨c,h,rfl⟩⟩
    exact LinearMap.mem_ker.mpr ((onHom_eval a c x rfl).symm.trans
      (DFunLike.congr_fun (LinearMap.mem_ker.mp ha) x))
  cases d with
  | zero =>
    apply (Submodule.mem_bot K).mpr
    change a.val = 0
    funext x
    have hh := LinearMap.mem_ker.mp (hc (show Finsupp.single x (1:K) ∈
      cycles K (⊥ : X.Subcomplex) 0 from Submodule.mem_top))
    simpa using hh
  | succ d =>
    let f : Chains K X (d+1) →ₗ[K] Chains K X d := Finsupp.linearCombination K (boundary K)
    have h : f.ker ≤ (Finsupp.linearCombination K a.val).ker := by
      intro c hh
      apply hc
      rw [cycles, Submodule.mem_comap, sub_bot, Submodule.mem_bot]
      exact LinearMap.mem_ker.mp hh
    obtain ⟨t,ht⟩ := factor f _ h
    refine ⟨fun x => t (Finsupp.single x 1),?_⟩
    funext x
    simpa only [δ,Submodule.subtype_apply,f,Finsupp.linearCombination_single,one_smul,boundary,map_sum,
      map_smul] using ht (Finsupp.single x 1)

theorem le_ker (K : Type v) [Field K] (X : SSet.{u}) (d : ℕ) :
    coboundaries K X d ≤ (kronecker K X d).ker := by
  intro a ha
  cases d with
  | zero =>
    have hz : a.val = 0 := (Submodule.mem_bot K).mp ha
    rw [show a = 0 from Subtype.ext hz]
    exact zero_mem _
  | succ d =>
    obtain ⟨v,hv⟩ : ∃ v, δ K v = a.val := ha
    apply LinearMap.mem_ker.mpr
    ext x
    let c := representative ⊥ x
    have h := cycle_test ⊥ c (represents ⊥ x).1 v (fun _ hx => False.elim hx)
    change onHom a x = 0
    rw [onHom_eval a c x (represents ⊥ x).2, lc_eval, ← hv]
    exact h

theorem pairing (K : Type v) [Field K] (X : SSet.{u}) (d : ℕ) :
    ∃ E : Cohomology K X d ≃ₗ[K] (homology K (⊥ : X.Subcomplex) d →ₗ[K] K),
      ∀ a : cocycles K X d, ∀ (c : Chains K X d) (x : homology K (⊥ : X.Subcomplex) d),
      (relations K ⊥ d).mkQ c = x.val →
      E ((coboundaries K X d).mkQ a) x = Finsupp.linearCombination K a.val c := by
  let h := le_antisymm (le_ker K X d) (ker_le K X d)
  exact ⟨(Submodule.quotEquivOfEq _ _ h).trans
    ((kronecker K X d).quotKerEquivOfSurjective (surj K X d)), onHom_eval⟩

end Absolute

end
end CapVolume
