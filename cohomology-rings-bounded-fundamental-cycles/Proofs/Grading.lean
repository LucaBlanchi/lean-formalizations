module

public import Proofs.Paths
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace ProductRigidity

variable {K V B ι : Type*} [RCLike K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup B] [NormedSpace K B]
  {m : B →L[K] B →L[K] B} {w : B →L[K] K} {f : V →L[K] B}
  {A : ι → V →L[K] V} {D : ι → B →L[K] B}
  [Fintype ι] {σ : ι → ι}

/-- Graded adjointness of complementary projections for a top-degree functional. -/
theorem adjoint (hs : Function.Injective σ) (hb : ∀ b, ∑ i, D i b = b)
    (ht : ∀ i j, i ≠ σ j → ∀ x y, w (m (D i x) (D j y)) = 0)
    (i : ι) (x y : B) : w (m x (D i y)) = w (m (D (σ i) x) y) := by
  calc
    _ = w (m (∑ j, D j x) (D i y)) := by rw [hb]
    _ = w (m (D (σ i) x) (D i y)) := by
      change w (m.flip (D i y) (∑ j, D j x)) = _
      rw [map_sum, map_sum, Finset.sum_eq_single (σ i)]
      · rfl
      · exact fun j _ h => ht j i h _ _
      · simp
    _ = w (m (D (σ i) x) (∑ j, D j y)) := by
      rw [map_sum, map_sum, Finset.sum_eq_single i]
      · exact fun j _ h => ht _ j (fun H => h (hs H.symm)) _ _
      · simp
    _ = _ := by rw [hb]

theorem twisted_trace {sign : ι → ι → K}
    (hv : ∀ x, ∑ i, A i x = x) (hb : ∀ b, ∑ i, D i b = b)
    (hd : ∀ i x, D i (f x) = f (A i x))
    (hs : Function.Involutive σ)
    (ht : ∀ i j, i ≠ σ j → ∀ x y, w (m (D i x) (D j y)) = 0)
    (hc : ∀ i j x y, m (D i x) (D j y) = sign i j • m (D j y) (D i x))
    (y : V) : ∃ z, ∀ b, w (m b (f y)) = w (m (f z) b) := by
  refine ⟨∑ j, sign (σ j) j • A j y, fun b => ?_⟩
  change _ = w (m.flip b (f _))
  nth_rw 1 [← hv y]
  rw [map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, map_smul, ← hd]
  change w (m b (D j (f y))) = sign (σ j) j • w (m (D j (f y)) b)
  have L : w (m b (D j (f y))) = w (m (D (σ j) b) (D j (f y))) := by
    nth_rw 1 [← hb b]
    change w (m.flip (D j (f y)) (∑ i, D i b)) = _
    rw [map_sum, map_sum, Finset.sum_eq_single (σ j)]
    · rfl
    · exact fun i _ h => ht i j h _ _
    · simp
  have R : w (m (D j (f y)) b) = w (m (D j (f y)) (D (σ j) b)) := by
    nth_rw 1 [← hb b]
    rw [map_sum, map_sum, Finset.sum_eq_single (σ j)]
    · exact fun i _ h => ht j i (fun H => h ((hs i).symm.trans (congrArg σ H.symm))) _ _
    · simp
  rw [L, R, hc, map_smul]

theorem nondegenerate [FiniteDimensional K V] (hv : ∀ x, ∑ i, A i x = x)
    (hb : ∀ b, ∑ i, D i b = b)
    (hd : ∀ i x, D i (f x) = f (A i x))
    (hs : Function.Involutive σ)
    (ht : ∀ i j, i ≠ σ j → ∀ x y, w (m (D i x) (D j y)) = 0)
    (hp : ∀ i x, (∀ y, w (m (f (A (σ i) y)) (f (A i x))) = 0) → A i x = 0) :
    ((test m f w).comp f).IsInvertible := by
  let L := ((test m f w).comp f).toLinearMap
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    intro x hx
    have H : ∀ y, w (m (f y) (f x)) = 0 := fun y => DFunLike.congr_fun hx y
    rw [← hv x]
    apply Finset.sum_eq_zero
    intro i _
    apply hp i x
    intro y
    rw [← hd, ← hd]
    have HH : w (m (D (σ i) (f y)) (D i (f x))) = w (m (f y) (D i (f x))) := by
      nth_rw 2 [← hb (f y)]
      change _ = w (m.flip (D i (f x)) (∑ j, D j (f y)))
      rw [map_sum, map_sum, Finset.sum_eq_single (σ i)]
      · rfl
      · exact fun j _ h => ht j i h _ _
      · simp
    rw [HH, adjoint hs.injective hb ht, hd, H]
  let e : (V →ₗ[K] K) ≃ₗ[K] (V →L[K] K) := LinearMap.toContinuousLinearMap
  have hdim : Module.finrank K V = Module.finrank K (V →L[K] K) :=
    (Subspace.dual_finrank_eq (K := K) (V := V)).symm.trans e.finrank_eq
  exact ⟨(LinearEquiv.ofBijective L ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp inj⟩).toContinuousLinearEquiv,
    rfl⟩

end ProductRigidity
