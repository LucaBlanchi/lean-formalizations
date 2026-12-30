module

public import Proofs.Geo.TorsionCard

/-! The rank consumed by front coboundaries beside the cap images. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Front

open BoundaryMinors

open Profile Module

lemma exact_cast (f : X _⦋d⦌ → ℤ) (e : f ∈ exacts ℤ X d) :
    (fun x => (f x:ℚ)) ∈ exacts ℚ X d := by
  cases d with
  | zero =>
    rw [show f = 0 from e,show (fun x => ((0 : X _⦋0⦌ → ℤ) x:ℚ)) = 0 by ext;simp]
    exact zero_mem _
  | succ d =>
    obtain ⟨g,rfl⟩ : ∃ g, δ ℤ g = f := e
    refine ⟨fun x => (g x:ℚ),?_⟩
    ext;simp [δ]

lemma cap_dimension {K : Type*} [Field K] (A : X.Subcomplex) (c : Chains K X m)
    (hc : RelativeCycle A c) (u : Detects A c) (d : ℕ) (l : d ≤ m) :
    finrank K (Cohomology K X d) = finrank K (cap A c d).range := by
  have t : coboundaries K X d = (cap A c d).ker :=
    le_antisymm (cap_kills_exacts A c hc d l)
      (fun a h => u _ l a (LinearMap.mem_ker.mp h))
  unfold Cohomology
  rw [t]
  exact (cap A c d).quotKerEquivRange.finrank_eq

variable {z : Chains ℤ X m}

lemma vectors_card {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (v : Fin n → V) (F : Fin n → V →ₗ[ℚ] ℚ) (t : Fin n → ℚ) (ht : ∀ j, t j ≠ 0)
    (D : Matrix (Fin n) (Fin n) ℤ) (h : D.det ≠ 0)
    (a : ∀ i j, F j (v i) = t j * (D j i:ℚ)) : n ≤ finrank ℚ V := by
  have l : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro x q
    let H := D.map (Int.castRingHom ℚ)
    have E : H.det ≠ 0 := by
      change ((Int.castRingHom ℚ).mapMatrix D).det ≠ 0
      rw [←RingHom.map_det,Int.coe_castRingHom]
      exact Int.cast_ne_zero.mpr h
    have r : H *ᵥ x = H *ᵥ 0 := by
      rw [mulVec_zero]
      ext j
      have b := congrArg (F j) q
      rw [map_sum,map_zero] at b
      apply mul_left_cancel₀ (ht j)
      rw [Pi.zero_apply,mul_zero,mulVec,dotProduct,mul_sum]
      apply Eq.trans _ b
      apply sum_congr rfl
      intro i _
      rw [map_smul,a]
      change t j * ((D j i:ℚ) * x i) = x i * (t j * (D j i:ℚ))
      ring
    exact fun i => congrFun (mulVec_injective_of_det_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero E) r) i
  simpa using l.fintype_card_le_finrank

lemma pivot_vectors (hz : RelativeCycle A z) (p : d ≤ m)
    [DecidableEq J] {B : Matrix (rational z).support J ℤ} (e : Incidence (rational z).support d B)
    (s : Fin n → (rational z).support) (c : J → Option (Fin n)) (h : (minor B s c).det ≠ 0) :
    let W := layers (rational z) {d}
    let g := (readBack A (rational z) (m-d)).domRestrict W
    n ≤ finrank ℚ g.ker := by
  intro W g
  let D := minor B s c
  have cols (i : Fin n) : ∃ f ∈ exacts ℤ X d, eval (rational z).support f = fun x => (B * paint c) x i := by
    apply (e.exacts _).mpr
    exact ⟨fun j => paint c j i,rfl⟩
  choose f u w using cols
  let a (i : Fin n) : cocycles ℚ X d :=
    ⟨_,exacts_le _ _ _ (exact_cast _ (u i))⟩
  have t (i : Fin n) : word (rational z) d (a i) ∈ W := by
    simp only [W,layers,sup_singleton]
    exact LinearMap.mem_range_self _ _
  let v (i : Fin n) : g.ker := ⟨⟨_,t i⟩,by
    apply LinearMap.mem_ker.mpr
    exact LinearMap.mem_ker.mp (cap_kills_exacts A (rational z)
      (change_cycle _ hz) d p (show a i ∈ _ from exact_cast _ (u i)))⟩
  let F (i : Fin n) : g.ker →ₗ[ℚ] ℚ := (LinearMap.proj (s i)).comp (W.subtype.comp g.ker.subtype)
  refine vectors_card v F (fun i => rational z (s i)) (fun i => Finsupp.mem_support_iff.mp
    (s i).property) D h ?_
  intro i j
  have y : f i (front d (s j).val) = D j i := congrFun (w i) (s j)
  exact congrArg (fun a : ℤ => rational z (s j) * (a:ℚ)) y

end Front

end CapVolume
