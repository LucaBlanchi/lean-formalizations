module

public import Proofs.Singular
public import Proofs.Geo.FundMass
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! A lattice bound from any maximal compressed minor. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Front

open BoundaryMinors

abbrev Lattice (D : Matrix (Fin n) (Fin n) ℤ) := (Fin n → ℤ) ⧸ D.mulVecLin.range

lemma index (D : Matrix (Fin n) (Fin n) ℤ) (e : D.det ≠ 0) :
    Nat.card (Lattice D) = D.det.natAbs := by
  let f := D.mulVecLin
  have t : Function.Injective f :=
    mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero e)
  have g := f.range.natAbs_det_equiv (LinearEquiv.ofInjective f t)
  change (LinearMap.det (Matrix.toLin' D)).natAbs = Nat.card (Lattice D) at g
  rwa [LinearMap.det_toLin',eq_comm] at g

lemma finite_lattice (D : Matrix (Fin n) (Fin n) ℤ) (e : D.det ≠ 0) :
    Finite (Lattice D) :=
  Nat.finite_of_card_ne_zero ((index D e).trans_ne (Int.natAbs_ne_zero.mpr e))

variable [DecidableEq I] [DecidableEq J] [Nonempty I]
  {B : Matrix I J ℤ} {s : Fin n → I} {c : J → Option (Fin n)}

lemma annihilate (e : (minor B s c).det ≠ 0) (v : ¬ feasible B 0 (n+1)) (x : I → ℤ)
    (t : ∀ i, x (s i) = 0) (r : ℤ) (u : r ≠ 0) (y : J → ℤ) (h : r • x = B *ᵥ y) :
    x = 0 := by
  let D := minor B s c
  let F := B * paint c
  ext i
  let a := (F i ᵥ* D.adjugate) ᵥ* pick s
  have p : a ᵥ* F = D.det • F i := by
    unfold a F
    rw [vecMul_vecMul,pick_mul]
    change (F i ᵥ* D.adjugate) ᵥ* D = _
    rw [vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one]
  let w : I → ℤ := D.det • Pi.single i 1 - a
  have b : w ᵥ* B = 0 := by
    apply recover B s c (.inl rfl) e v
    rw [show w = _ from rfl,sub_vecMul,smul_vecMul,single_one_vecMul,p,sub_eq_zero];rfl
  have z : w ⬝ᵥ (r • x) = 0 := by rw [h,dotProduct_mulVec,b,zero_dotProduct]
  have g : a ⬝ᵥ x = 0 := by
    have d : pick s *ᵥ x = 0 := by
      ext k
      simp [pick,mulVec,dotProduct,ite_mul,t]
    rw [show a = _ from rfl,←dotProduct_mulVec,d,dotProduct_zero]
  rw [dotProduct_smul,show w = _ from rfl,sub_dotProduct,g,sub_zero,smul_dotProduct,
    single_dotProduct,one_mul,smul_eq_mul,smul_eq_mul] at z
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left u)).resolve_left e

end Front

end CapVolume
