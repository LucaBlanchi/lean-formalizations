module

public import Proofs.LocalLength

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u v w
variable {X : SSet.{u}} {R : Type v} [CommRing R] {K : Type v} [Field K]
  {V : Type w} [AddCommGroup V] [Module R V] {t m n d e q : ℕ}

namespace Transport
variable (S : Transport X R t)

open Module

theorem finite_image (S : Transport X K t) (A : X.Subcomplex) (α : homology K A m) (d : ℕ) :
    FiniteDimensional K (S.image A α d) := by
  let c := representative A α
  apply Submodule.finiteDimensional_of_le (S₂ := (S.read A c (m-d)).range)
  exact LinearMap.range_comp_le_range _ _

theorem field_bound (S : Transport X K t) (A : X.Subcomplex) (α : homology K A m) (ε : ℕ) :
    ∑ d ∈ degrees m ε, finrank K (S.image A α d) ≤ t * volume A α := by
  obtain ⟨c, hc, he, hv⟩ := reduced A α
  let s := degrees m ε
  have h : ∀ d ∈ s, d ≤ m ∧ d % 2 = ε := by
    intro d hd
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1), (mem_filter.mp hd).2⟩
  have hℓ := S.length_layers A α c hc he s ε h
  have hf (d : ℕ) := S.finite_image A α d
  simp only [length_eq_finrank] at hℓ
  have h₁ : ∑ d ∈ s, finrank K (S.image A α d) ≤ finrank K (S.layers c s) := by
    exact_mod_cast hℓ
  refine h₁.trans ?_
  simpa [hv, mul_comm, Module.finrank_pi_fintype] using
    (Submodule.finrank_le (S.layers c s))

theorem dual_bound (S : Transport X K t) (A : X.Subcomplex) (α : homology K A m) (ε : ℕ)
    (h : ∀ d, d ≤ m → ∀ a : (S.diff d).ker,
      S.capL A (representative A α) d a = 0 → a ∈ S.localCob d) :
    ∑ d ∈ degrees m ε, finrank K (S.LocalCohomology d) ≤ t * volume A α := by
  refine le_trans (le_of_eq ?_) (S.field_bound A α ε)
  refine sum_congr rfl fun d hd => ?_
  let f := S.capL A (representative A α) d
  have hker : S.localCob d = f.ker := le_antisymm
    (S.kills_exacts A _ (represents A α).1 d (Nat.le_of_lt_succ (mem_range.mp
      (mem_filter.mp hd).1)))
    (fun a ha => h d (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)) a ha)
  unfold LocalCohomology
  rw [hker]
  exact LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)

end Transport

end
end CapVolume
