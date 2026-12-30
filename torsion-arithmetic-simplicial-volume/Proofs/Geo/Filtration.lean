module

public import Proofs.Geo.Cap

@[expose] public section

open scoped Simplicial
open Finset Module
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {m : ℕ}

theorem layers_le (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    layers c s ≤ (readBack A c (m-e)).ker := by
  refine Finset.sup_le ?_
  intro d hd x hx
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hx
  exact LinearMap.mem_ker.mpr (lower_zero A c hc d e (h d hd).1 he (h d hd).2 a)

/-- The weighted evaluation at each new degree realizes its cap image on
the corresponding filtered space. -/
theorem restrict_range (A : X.Subcomplex) (c : Chains R X m) (hc : RelativeCycle A c)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    ((readBack A c (m-e)).domRestrict (layers c (insert e s))).range =
      (cap A c e).range := by
  rw [LinearMap.range_domRestrict, cap, LinearMap.range_comp]
  unfold layers
  rw [Finset.sup_insert, Submodule.map_sup]
  apply sup_eq_left.mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
  rw [LinearMap.mem_ker.mp (layers_le A c hc s e he h hz)]
  exact zero_mem _

theorem layer_step (A : X.Subcomplex) (c : Chains K X m) (hc : RelativeCycle A c)
    (s : Finset ℕ) (e : ℕ) (he : e ≤ m) (h : ∀ i ∈ s, i < e ∧ i % 2 = e % 2) :
    finrank K (cap A c e).range + finrank K (layers c s) ≤ finrank K (layers c (insert e s)) := by
  let W := layers c (insert e s)
  let f := (readBack A c (m-e)).domRestrict W
  have hsub : layers c s ≤ W := by
    unfold W layers
    rw [Finset.sup_insert]
    exact le_sup_right
  have hi : layers c s ≤ f.ker.map W.subtype := by
    intro x hx
    refine Submodule.mem_map.mpr ⟨⟨x, hsub hx⟩, ?_, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (layers_le A c hc s e he h hx))
  have hk := (Submodule.finrank_mono hi).trans (Submodule.finrank_map_le W.subtype f.ker)
  rw [← restrict_range A c hc s e he h]
  exact (Nat.add_le_add_left hk _).trans (le_of_eq f.finrank_range_add_finrank_ker)

theorem layer_bound (A : X.Subcomplex) (c : Chains K X m) (hc : RelativeCycle A c)
    (s : Finset ℕ) (ε : ℕ) (h : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε) :
    ∑ d ∈ s, finrank K (cap A c d).range ≤ finrank K (layers c s) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert e s hs ih =>
    have he := h e (mem_insert_self _ _)
    have ht : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε := fun d hd => h d (mem_insert_of_mem hd)
    have hi : ∀ i ∈ s, i < e ∧ i % 2 = e % 2 :=
      fun i hi => ⟨hs i hi, (ht i hi).2.trans he.2.symm⟩
    rw [sum_insert (show e ∉ s from fun h' => lt_irrefl e (hs e h'))]
    exact (Nat.add_le_add_left (ih ht) _).trans (layer_step A c hc s e he.1 hi)

theorem bound (A : X.Subcomplex) (c : Chains K X m) (hc : RelativeCycle A c)
    (ε : ℕ) : ∑ d ∈ degrees m ε, finrank K (cap A c d).range ≤ c.support.card := by
  have h : ∀ d ∈ degrees m ε, d ≤ m ∧ d % 2 = ε := by
    intro d hd
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
  refine (layer_bound A c hc _ ε h).trans ((Submodule.finrank_le _).trans ?_)
  simp
end
end CapVolume
