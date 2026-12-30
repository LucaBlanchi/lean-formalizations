module

public import Proofs.Geo.Graded

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {m : ℕ}

theorem length_step (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    Module.length R (capImage A α e) + Module.length R (layers c s) ≤
      Module.length R (layers c (insert e s)) := by
  let W := layers c (insert e s)
  let U := (layers c s).comap W.subtype
  have hw : layers c s ≤ W := Finset.sup_mono (subset_insert _ _)
  let i : layers c s →ₗ[R] U :=
    ((layers c s).inclusion hw).codRestrict U (fun x => x.property)
  have hi : Function.Injective i := fun x y h => Subtype.ext (congrArg (fun z : U => z.val.val) h)
  obtain ⟨f, hf⟩ := graded_surjective A α c hc hα s e he h
  have heq : Module.length R W = Module.length R U + Module.length R (GradedPiece c s e) :=
    Module.length_eq_add_of_exact U.subtype U.mkQ U.subtype_injective U.mkQ_surjective
      (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
  rw [heq, add_comm]
  exact add_le_add (Module.length_le_of_injective i hi) (Module.length_le_of_surjective f hf)

theorem length_layers (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val)
    (s : Finset ℕ) (ε : ℕ) (h : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε) :
    ∑ d ∈ s, Module.length R (capImage A α d) ≤ Module.length R (layers c s) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert e s hs ih =>
    have he := h e (mem_insert_self _ _)
    have ht : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε := fun d hd => h d (mem_insert_of_mem hd)
    have hi : ∀ i ∈ s, i < e ∧ i % 2 = e % 2 :=
      fun i hi => ⟨hs i hi, (ht i hi).2.trans he.2.symm⟩
    rw [sum_insert (show e ∉ s from fun h' => lt_irrefl e (hs e h'))]
    exact (add_le_add le_rfl (ih ht)).trans (length_step A α c hc hα s e he.1 hi)

theorem length_bound (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, Module.length R (capImage A α d) ≤
      ∑ j : c.support, Module.length R (R ∙ c j) := by
  let s := degrees m ε
  have h : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε := by
    intro d hd
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
  let i : layers c s →ₗ[R] ((j : c.support) → ↥(R ∙ c j)) :=
    LinearMap.pi (fun j => ((LinearMap.proj j).comp (layers c s).subtype).codRestrict (R ∙ c j)
      (fun x => Submodule.mem_pi.mp (layers_weighted c s x.property) j (Set.mem_univ _)))
  have hi : Function.Injective i := by
    intro x y he
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  refine (length_layers A α c hc hα s ε h).trans ?_
  simpa only [Module.length_pi_of_fintype] using Module.length_le_of_injective i hi

end
end CapVolume
