module

public import Proofs.Geo.Cartesian

/-! Uniform boundary at zero, reindexing and augmentation. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

def diff (X : SSet.{u}) : (d : ℕ) → Chains ℤ X d →ₗ[ℤ] Chains ℤ X (d-1) := fun d => match d with
  | 0 => 0
  | _d+1 => bd ℤ

lemma diff_eq (x : Chains ℤ X (m+1)) : diff X (m+1) x = bd ℤ x := rfl

@[simp] lemma diff_zero (x : Chains ℤ X 0) : diff X 0 x = 0 := rfl

lemma diff_unit (x : X _⦋m+1⦌) : diff X (m+1) (unit x) =
    ∑ i ∈ range (m+2), (-1:ℤ)^i • unit (face i x) := by
  rw [diff_eq,bd,Finsupp.linearCombination_single,one_smul]
  rfl

lemma closed (x : Chains ℤ X m) : RelativeCycle ⊥ x ↔ diff X m x = 0 := by
  cases m with
  | zero => exact iff_of_true trivial rfl
  | succ => exact absolute _

@[simp] lemma square (x : Chains ℤ X m) : diff X (m-1) (diff X m x) = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    have h : diff X (m+1) x ∈ relations ℤ ⊥ m := (fills _).mpr ⟨x,rfl⟩
    exact (closed _).mp ((mem_cycles _ _).mp (relations_le _ _ _ h))

universe w
lemma compose {T : SSet.{w}} (f : X _⦋m⦌ → Z _⦋n⦌) (g : Z _⦋n⦌ → T _⦋k⦌)
    (x : Chains ℤ X m) : push g (push f x) = push (g ∘ f) x := by
  have t : (push g).comp (push f) = push (g ∘ f) := on_cells fun i => by simp
  exact LinearMap.congr_fun t x

lemma push_diff (f : ∀ {i}, X _⦋i⦌ → Z _⦋i⦌)
    (h : ∀ {i} (x : X _⦋i+1⦌) j, face j (f x) = f (face j x))
    (x : Chains ℤ X m) : diff Z m (push (@f m) x) = push (@f (m-1)) (diff X m x) := by
  have t : (diff Z m).comp (push (@f m)) = (push (@f (m-1))).comp (diff X m) := by
    refine on_cells fun i => ?_
    cases m with
    | zero => simp only [LinearMap.comp_apply,diff_zero,map_zero]
    | succ m => simp only [LinearMap.comp_apply,push_unit,diff_unit,h,map_sum,map_smul]
  exact LinearMap.congr_fun t x

def augmentation (X : SSet.{u}) : Chains ℤ X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => 1)

@[simp] lemma aug_unit (x : X _⦋0⦌) : augmentation X (unit x) = 1 := by
  simp [augmentation,unit]

lemma aug_push (f : X _⦋0⦌ → Z _⦋0⦌) (x : Chains ℤ X 0) :
    augmentation Z (push f x) = augmentation X x := by
  have t : (augmentation Z).comp (push f) = augmentation X := on_cells fun i => by simp
  exact LinearMap.congr_fun t x

end External

end CapVolume
