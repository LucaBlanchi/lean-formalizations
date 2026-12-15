module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic

@[expose] public section

namespace Matrices
open Set MeasureTheory
noncomputable section

variable {G X : Type*} [Group G] [MulAction G X]

def firstOrbitDomain (U : ℕ → Set X) : Set X :=
  {x | ∃ n, x ∈ U n ∧ ∀ m < n, ∀ g : G, g • x ∉ U m}

 theorem firstOrbitDomain_covers (U : ℕ → Set X)
    (hc : ∀ x : X, ∃ n, ∃ g : G, g • x ∈ U n) :
    ∀ x : X, ∃ g : G, g • x ∈ firstOrbitDomain (G := G) U := by
  classical
  intro x
  let P := fun n => ∃ g : G, g • x ∈ U n
  have hp : ∃ n, P n := hc x
  obtain ⟨g,hg⟩ := Nat.find_spec hp
  refine ⟨g,Nat.find hp,hg,?_⟩
  intro m hm h hh
  apply Nat.find_min hp hm
  exact ⟨h*g,by simpa only [mul_smul] using hh⟩

 theorem firstOrbitDomain_small (U : ℕ → Set X)
    (hs : ∀ n, ∀ x ∈ U n, ∀ g : G, g • x ∈ U n → g=1)
    {x : X} (hx : x ∈ firstOrbitDomain (G := G) U) {g : G}
    (hg : g • x ∈ firstOrbitDomain (G := G) U) : g=1 := by
  obtain ⟨n,hn,hN⟩ := hx
  obtain ⟨m,hm,hM⟩ := hg
  have he : n=m := by
    apply Nat.le_antisymm
    · by_contra h
      exact hN m (by omega) g hm
    · by_contra h
      apply hM n (by omega) g⁻¹
      simpa only [inv_smul_smul] using hn
  subst m
  exact hs n x hn g hm

 theorem firstOrbitDomain_unique (U : ℕ → Set X)
    (hc : ∀ x : X, ∃ n, ∃ g : G, g • x ∈ U n)
    (hs : ∀ n, ∀ x ∈ U n, ∀ g : G, g • x ∈ U n → g=1) :
    ∀ x : X, ∃! g : G, g • x ∈ firstOrbitDomain (G := G) U := by
  intro x
  obtain ⟨g,hg⟩ := firstOrbitDomain_covers U hc x
  refine ⟨g,hg,?_⟩
  intro h hh
  have he := firstOrbitDomain_small U hs hg
    (g := h*g⁻¹) (by simpa only [mul_smul,inv_smul_smul] using hh)
  exact (mul_inv_eq_one.mp he)


 theorem firstOrbitDomain_measurable [Countable G] [MeasurableSpace X]
    [MeasurableConstSMul G X] (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n)) :
    MeasurableSet (firstOrbitDomain (G := G) U) := by
  have he : firstOrbitDomain (G := G) U =
      ⋃ n : ℕ, U n ∩ ⋂ m : ℕ, ⋂ (_ : m < n), ⋂ g : G,
        ((fun x : X => g • x) ⁻¹' U m)ᶜ := by
    ext x
    simp only [firstOrbitDomain, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      mem_iInter, mem_compl_iff, mem_preimage]
  rw [he]
  exact MeasurableSet.iUnion fun n => (hU n).inter
    (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun g => ((hU m).preimage (measurable_const_smul g)).compl)

 theorem firstOrbitDomain_fundamental [Countable G] [MeasurableSpace X]
    [MeasurableConstSMul G X] (U : ℕ → Set X) (hU : ∀ n, MeasurableSet (U n))
    (hc : ∀ x : X, ∃ n, ∃ g : G, g • x ∈ U n)
    (hs : ∀ n, ∀ x ∈ U n, ∀ g : G, g • x ∈ U n → g=1)
    (μ : Measure X) : IsFundamentalDomain G (firstOrbitDomain (G := G) U) μ :=
  IsFundamentalDomain.mk' (firstOrbitDomain_measurable U hU).nullMeasurableSet
    (firstOrbitDomain_unique U hc hs)

end
end Matrices
