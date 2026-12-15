module

public import Matrices.LocalOrderPull
public import Matrices.LocalOrderProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset
open scoped TensorProduct

variable {p a d k n : ℕ} [Fact p.Prime] {O B : Type} [CommRing O] [CommRing B]
    [Algebra ℤ_[p] B] [IsAddTorsionFree O] [Module.Free ℤ O] [Module.Finite ℤ O]

namespace Completion

variable (D : Completion p d O B) (P : PowerOrder O k)

def latticeSet (a : ℕ) := {H : Submodule ℤ_[p] (Fin a → B) | D.IsLattice P H}

theorem count_le (a : ℕ) :
    (D.latticeSet P a).Finite ∧ (D.latticeSet P a).ncard ≤ P.localCount a p := by
  let S := {H : Submodule ℤ (Fin a → O) | P.IsLocal p H}
  have hf : S.Finite := (P.local_bound (a := a) le_rfl (Fact.out : p.Prime)).1
  have hm : Set.MapsTo D.pull (D.latticeSet P a) S :=
    fun _ h => D.pull_local P h
  have hi : Set.InjOn D.pull (D.latticeSet P a) := by
    intro H h J j hj
    exact le_antisymm (D.pull_inclusion P h j hj.le) (D.pull_inclusion P j h hj.ge)
  exact ⟨Set.Finite.of_injOn hm hi hf,Set.ncard_le_ncard_of_injOn D.pull
    (fun _ h => hm h) hi hf⟩

theorem lattice_bound (hn : a*(k+1) ≤ n) :
    let δ := P.R.toAddSubgroup.index.factorization p
    (D.latticeSet P a).Finite ∧
    (D.latticeSet P a).ncard ≤ p^(a^2*δ) * (1+δ)^localExponent n :=
  ⟨(D.count_le P a).1,(D.count_le P a).2.trans (P.local_bound hn Fact.out).2⟩

end Completion

namespace PowerOrder

variable (P : PowerOrder O k)

def completion (p : ℕ) [Fact p.Prime] :
    Completion p (k+1) O (ℤ_[p] ⊗[ℤ] O) where
  f := Algebra.TensorProduct.includeRight.toRingHom
  b := Module.finBasisOfFinrankEq ℤ O P.actual_degree
  c := (Module.finBasisOfFinrankEq ℤ O P.actual_degree).baseChange ℤ_[p]
  eq := fun i => (Basis.baseChange_apply _ _ i).symm

/-- Lemma 3 for the p-adic order. Saturation and stability imply containment
of the conductor, so no additional full-rank or compactness hypothesis is needed. -/
theorem padic_bound (p : ℕ) [Fact p.Prime] (hn : a*(k+1) ≤ n) :
    let δ := P.R.toAddSubgroup.index.factorization p
    let L := (P.completion p).latticeSet P a
    L.Finite ∧ L.ncard ≤ p^(a^2*δ) * (1+δ)^localExponent n :=
  (P.completion p).lattice_bound P hn

def padicCount (a p : ℕ) : ℕ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    ((P.completion p).latticeSet P a).ncard
  else 1

omit [Fact p.Prime] in
theorem padicCount_le (a : ℕ) (hp : p.Prime) : P.padicCount a p ≤ P.localCount a p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicCount,dite_eq_left hp]
  exact ((P.completion p).count_le P a).2

theorem padic_product (hn : a*(k+1) ≤ n) :
    let m := P.R.toAddSubgroup.index
    (∏ p ∈ m.primeFactors,P.padicCount a p) ≤ m^(a^2) * m.divisors.card^localExponent n := by
  intro m
  exact (prod_le_prod₀ (s := m.primeFactors) (fun _ _ => Nat.zero_le _)
    (fun _ h => P.padicCount_le a (Nat.prime_of_mem_primeFactors h))).trans (P.product_bound hn)

end PowerOrder
end
end Matrices.LocalOrder
