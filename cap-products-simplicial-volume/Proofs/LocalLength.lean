module

public import Proofs.LocalDescend

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {m t : ℕ}

namespace Transport
variable (S : Transport X R t)

def layers (c : Chains R X m) (s : Finset ℕ) : Submodule R (↥c.support → Fin t → R) :=
  s.sup fun i => (S.eval c i).range

abbrev Step (c : Chains R X m) (s : Finset ℕ) (e : ℕ) :=
  (S.layers c (insert e s)) ⧸ (S.layers c s).comap (S.layers c (insert e s)).subtype

theorem layers_le (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    S.layers c s ≤ (S.read A c (m-e)).ker := by
  refine Finset.sup_le ?_
  intro d hd x hx
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hx
  exact LinearMap.mem_ker.mpr (S.lower_zero A c hc d e (h d hd).1 he (h d hd).2 a)

/-- The weighted evaluation at each new degree realizes its cap image on
the corresponding filtered space. -/
theorem restrict_range (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    ((S.read A c (m-e)).domRestrict (S.layers c (insert e s))).range =
      (S.capL A c e).range := by
  rw [LinearMap.range_domRestrict, capL, LinearMap.range_comp]
  unfold layers
  rw [Finset.sup_insert, Submodule.map_sup]
  apply sup_eq_left.mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
  rw [LinearMap.mem_ker.mp (S.layers_le A c hc s e he h hz)]
  exact zero_mem _

theorem graded_surjective (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    ∃ f : S.Step c s e →ₗ[R] S.image A α e, Function.Surjective f := by
  let W := S.layers c (insert e s)
  let U := (S.layers c s).comap W.subtype
  let g := (S.read A c (m-e)).domRestrict W
  have hr : g.range = S.image A α e := by
    rw [S.image_eq A α c hα e he]
    exact S.restrict_range A c hc s e he h
  let f := g.codRestrict (S.image A α e) (fun x => hr ▸ LinearMap.mem_range_self g x)
  have hk : U ≤ f.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact LinearMap.mem_ker.mp (S.layers_le A c hc s e he h hx)
  refine ⟨U.liftQ f hk, ?_⟩
  intro y
  have hy : y.val ∈ g.range := by rw [hr]; exact y.property
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
  exact ⟨U.mkQ x, Subtype.ext hx⟩

theorem length_step (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    Module.length R (S.image A α e) + Module.length R (S.layers c s) ≤
      Module.length R (S.layers c (insert e s)) := by
  let W := S.layers c (insert e s)
  let U := (S.layers c s).comap W.subtype
  have hw : S.layers c s ≤ W := Finset.sup_mono (subset_insert _ _)
  let i : S.layers c s →ₗ[R] U :=
    ((S.layers c s).inclusion hw).codRestrict U (fun x => x.property)
  have hi : Function.Injective i := fun x y h => Subtype.ext (congrArg (fun z : U => z.val.val) h)
  obtain ⟨f, hf⟩ := S.graded_surjective A α c hc hα s e he h
  have heq : Module.length R W = Module.length R U + Module.length R (S.Step c s e) :=
    Module.length_eq_add_of_exact U.subtype U.mkQ U.subtype_injective U.mkQ_surjective
      (by rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
  rw [heq, add_comm]
  exact add_le_add (Module.length_le_of_injective i hi) (Module.length_le_of_surjective f hf)

theorem length_layers (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val)
    (s : Finset ℕ) (ε : ℕ) (h : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε) :
    ∑ d ∈ s, Module.length R (S.image A α d) ≤ Module.length R (S.layers c s) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert e s hs ih =>
    have he := h e (mem_insert_self _ _)
    have ht : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε := fun d hd => h d (mem_insert_of_mem hd)
    have hi : ∀ i ∈ s, i < e ∧ i % 2 = e % 2 :=
      fun i hi => ⟨hs i hi, (ht i hi).2.trans he.2.symm⟩
    rw [sum_insert (show e ∉ s from fun h' => lt_irrefl e (hs e h'))]
    exact (add_le_add le_rfl (ih ht)).trans (S.length_step A α c hc hα s e he.1 hi)

theorem length_bound (A : X.Subcomplex) (α : homology R A m) (c : Chains R X m)
    (hc : RelativeCycle A c) (hα : (relations R A m).mkQ c = α.val) (ε : ℕ) :
    ∑ d ∈ degrees m ε, Module.length R (S.image A α d) ≤
      t * ∑ j : c.support, Module.length R (R ∙ c j) := by
  let s := degrees m ε
  have h : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε := by
    intro d hd
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩

  have hw (j : c.support) (k : Fin t) :
      S.layers c s ≤ (R ∙ c j).comap ((LinearMap.proj k).comp (LinearMap.proj j)) := by
    refine Finset.sup_le ?_
    intro d _ w hw
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hw
    exact Submodule.mem_span_singleton.mpr ⟨a.val (front d j.val) k, mul_comm _ _⟩
  let i : S.layers c s →ₗ[R] ((j : c.support) → Fin t → ↥(R ∙ c j)) :=
    LinearMap.pi (fun j => LinearMap.pi (fun k =>
      ((LinearMap.proj k).comp ((LinearMap.proj j).comp (S.layers c s).subtype)).codRestrict
        (R ∙ c j) (fun x => hw j k x.property)))
  have hi : Function.Injective i := by
    intro x y he
    exact Subtype.ext (funext fun j => funext fun k =>
      congrArg Subtype.val (congrFun (congrFun he j) k))
  refine (S.length_layers A α c hc hα s ε h).trans ?_
  simpa only [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sum] using Module.length_le_of_injective i hi

end Transport
end
end CapVolume
