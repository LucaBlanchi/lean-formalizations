module

public import Proofs.LocalField
public import Proofs.Graded

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

open scoped ENNReal

/-- An additive length on algebraic left modules. In the applications to
crossed products it is extended von Neumann dimension. -/
structure Dimension (D : Type u) [Ring D] where
  size : ∀ (M : Type u) [AddCommGroup M] [Module D M], ℝ≥0∞
  null : ∀ (M : Type u) [AddCommGroup M] [Module D M], Subsingleton M → size M = 0
  add : ∀ {A B C : Type u} [AddCommGroup A] [Module D A]
    [AddCommGroup B] [Module D B] [AddCommGroup C] [Module D C]
    (i : A →ₗ[D] B) (p : B →ₗ[D] C), Function.Injective i → Function.Surjective p →
    Function.Exact i p → size B = size A + size C

namespace Dimension

variable {D : Type u} [Ring D] {M N : Type u} [AddCommGroup M] [Module D M]
  [AddCommGroup N] [Module D N] (L : Dimension D)

theorem monotone (i : M →ₗ[D] N) (hi : Function.Injective i) : L.size M ≤ L.size N := by
  rw [L.add i i.range.mkQ hi i.range.mkQ_surjective
    (by rw [LinearMap.exact_iff, Submodule.ker_mkQ])]
  exact le_add_right le_rfl

theorem decreases (p : M →ₗ[D] N) (hp : Function.Surjective p) : L.size N ≤ L.size M := by
  rw [L.add p.ker.subtype p p.ker.subtype_injective hp
    (by rw [LinearMap.exact_iff, Submodule.range_subtype])]
  exact le_add_left le_rfl

theorem rank_null (p : M →ₗ[D] N) : L.size M = L.size p.ker + L.size p.range :=
  L.add p.ker.subtype p.rangeRestrict p.ker.subtype_injective (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
    (by rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])

/-- An estimate by coordinate projections, with no freeness assumption on M. -/
theorem coords {ι : Type v} (J : ι → Submodule D N) (s : Finset ι)
    (f : M →ₗ[D] (ι → N)) (hf : ∀ x j, f x j ∈ J j)
    (hi : ∀ x, (∀ j ∈ s, f x j = 0) → x = 0) :
    L.size M ≤ ∑ j ∈ s, L.size (J j) := by
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    have hs : Subsingleton M := ⟨fun x y => (hi x (by simp)).trans (hi y (by simp)).symm⟩
    rw [L.null M hs, sum_empty]
  | @insert j s hj ih =>
    let g := (LinearMap.proj j).comp f
    have h₁ : g.range ≤ J j := by
      rintro _ ⟨x, rfl⟩
      exact hf x j
    have h₂ : L.size g.range ≤ L.size (J j) :=
      L.monotone (Submodule.inclusion h₁) (Submodule.inclusion_injective h₁)
    rw [sum_insert hj, L.rank_null g, add_comm]
    refine add_le_add h₂ (ih (f.comp g.ker.subtype) (fun x => hf x.val) ?_)
    intro x hx
    apply Subtype.ext
    apply hi
    intro k hk
    rcases mem_insert.mp hk with rfl | hk'
    · exact LinearMap.mem_ker.mp x.property
    · exact hx k hk'

/-- The filtration lemma, independent of commutativity and local systems. -/
theorem layers {T : ℕ → Type u} [∀ i, AddCommGroup (T i)] [∀ i, Module D (T i)]
    (W : ℕ → Submodule D M) (b : ∀ i, M →ₗ[D] T i) (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → W i ≤ (b j).ker) :
    ∑ i ∈ s, L.size ((W i).map (b i)) ≤ L.size ↥(s.sup W) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hs ih =>
    have ht : ∀ i ∈ s, ∀ k ∈ s, i < k → W i ≤ (b k).ker :=
      fun i hi k hk => h i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    let U := (insert j s : Finset ℕ).sup W
    let V := s.sup W
    let f := (b j).domRestrict U
    have hu : V ≤ U := Finset.sup_mono (subset_insert _ _)
    have hz : V ≤ (b j).ker := Finset.sup_le fun i hi =>
      h i (mem_insert_of_mem hi) j (mem_insert_self _ _) (hs i hi)
    let i : V →ₗ[D] f.ker :=
      (Submodule.inclusion hu).codRestrict f.ker (fun x => hz x.property)
    have hi : Function.Injective i := fun x y he =>
      Subtype.ext (congrArg (fun z : f.ker => z.val.val) he)
    have hj : (W j).map (b j) ≤ f.range := by
      rw [show f = (b j).domRestrict U from rfl, LinearMap.range_domRestrict]
      exact Submodule.map_mono (Finset.le_sup (mem_insert_self _ _))
    rw [sum_insert (show j ∉ s from fun hj => lt_irrefl j (hs j hj)), L.rank_null f, add_comm]
    exact add_le_add ((ih ht).trans (L.monotone i hi))
      (L.monotone (Submodule.inclusion hj) (Submodule.inclusion_injective hj))

end Dimension

end
end CapVolume
