module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


open Submodule
namespace Matrices

/-- Frobenius-equivariant labelings of a permutation. -/
def Twisted {ι K : Type*} [Field K] (p : ℕ) (σ : Equiv.Perm ι) (v : ι → K) : Prop :=
  ∀ i, v (σ i) = v i ^ p

/-- Orbit sums of the powers of Frobenius span the whole coordinate space,
by independence of the distinct embeddings of the finite field. -/
theorem twisted_span {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (hs : σ ^ Module.finrank (ZMod p) K = 1) :
    span K {v : ι → K | Twisted p σ v} = ⊤ := by
  classical
  let m := Module.finrank (ZMod p) K
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K
  have hm : 0 < m := Module.finrank_pos
  have hF : F ^ m = 1 := by
    rw [show m = orderOf F from (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _).symm]
    exact pow_orderOf_eq_one _
  have hFp (x : K) : F x = x ^ p := by
    simp [F]
  let a : Fin m → K →* K := fun k => (F ^ k.val).toAlgHom.toRingHom.toMonoidHom
  have ha : Function.Injective a := by
    intro k l h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := F)
    · exact (show k.val < orderOf F by rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]; exact k.isLt)
    · exact (show l.val < orderOf F by rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]; exact l.isLt)
    · exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  let e (x : K) (k : Fin m) := (F ^ k.val) x
  have hsp : span K (Set.range e) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.mpr ((linearIndependent_monoidHom K K).comp a ha)
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, span_le]
  rintro _ ⟨j, rfl⟩
  let T : (Fin m → K) →ₗ[K] (ι → K) :=
    ∑ k : Fin m, (LinearMap.single K (fun _ : ι => K) ((σ ^ k.val) j)).comp
      (LinearMap.proj k)
  have hT (v : Fin m → K) (i : ι) :
      T v i = ∑ k : Fin m, if i = (σ ^ k.val) j then v k else 0 := by
    simp [T, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  have hsub : (span K (Set.range e)).map T ≤ span K {v : ι → K | Twisted p σ v} := by
    rw [map_span]
    apply span_mono
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    intro i
    rw [hT, hT, ← hFp, map_sum]
    let t (k : ℕ) := if σ i = (σ ^ k) j then (F ^ k) x else 0
    have hshift (k : Fin m) :
        F (if i = (σ ^ k.val) j then e x k else 0) = t (k.val + 1) := by
      simp [t, pow_succ', e, apply_ite F, Function.iterate_succ_apply']
    simp_rw [hshift]
    change ∑ k : Fin m, t k.val = ∑ k : Fin m, t (k.val + 1)
    rw [← Finset.sum_range, ← Finset.sum_range (fun n => t (n+1))]
    have hlast : t m = t 0 := by unfold t; rw [hF, show σ ^ m = 1 from hs, pow_zero, pow_zero]
    have hsum : (∑ i ∈ Finset.range m, t i) + t 0 = (∑ i ∈ Finset.range m, t (i+1)) + t 0 := by
      simpa only [hlast] using ((Finset.sum_range_succ t m).symm.trans
        (Finset.sum_range_succ' t m))
    exact add_right_cancel hsum
  apply hsub
  refine ⟨Pi.single (⟨0, hm⟩ : Fin m) 1, hsp.symm ▸ mem_top, ?_⟩
  ext i
  rw [hT, Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp [Pi.basisFun_apply, Pi.single_apply]
  · intro k _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

theorem twisted_basis {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod p) K] {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (hs : σ ^ Module.finrank (ZMod p) K = 1) :
    ∃ b : Module.Basis ι K (ι → K), ∀ i, Twisted p σ (b i) := by
  classical
  have h := (twisted_span (p := p) (K := K) σ hs).ge
  let b := Module.Basis.ofSpan h
  let e := b.indexEquiv (Pi.basisFun K ι)
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset h ⟨_,rfl⟩

end Matrices
