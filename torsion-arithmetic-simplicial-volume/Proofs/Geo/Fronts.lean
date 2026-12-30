module

public import Proofs.Geo.IndexDrop

/-! A finite integer matrix evaluating all coboundaries on selected front faces. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Front

open BoundaryMinors

def eval (S : Finset (X _⦋m⦌)) (f : X _⦋d⦌ → ℤ) := fun x : S => f (front d x.val)

structure Incidence [DecidableEq J] (S : Finset (X _⦋m⦌)) (d : ℕ) (B : Matrix S J ℤ) : Prop where
  rows : Boundary (slots d) 0 B
  exacts : ∀ x : S → ℤ, (∃ f ∈ CapVolume.exacts ℤ X d, eval S f = x) ↔ ∃ y, x = B *ᵥ y

lemma incidence (S : Finset (X _⦋m⦌)) (d : ℕ) :
    ∃ (T : Finset (X _⦋d⦌)) (B : Matrix S T ℤ), Incidence S (d+1) B := by
  let f (x : S) (i : ℕ) := CapVolume.face i (front (d+1) x.val)
  let T := univ.biUnion (fun x : S => (range (d+2)).image (f x))
  have g (x i) (h : i < d+2) : f x i ∈ T :=
    mem_biUnion.mpr ⟨x,mem_univ _,mem_image_of_mem _ (mem_range.mpr h)⟩
  let F (x : S) (i : ℕ) : T := ⟨f x (i%(d+2)),g x _ (Nat.mod_lt _ (by omega))⟩
  let B := alternating (d+1) F
  have eq (a : X _⦋d⦌ → ℤ) : eval S (δ ℤ a) = B *ᵥ fun x => a x.val := by
    funext x
    simp only [eval,δ,smul_eq_mul,B,alternating,mulVec,dotProduct,of_apply,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have e : (F x i).val = f x i := congrArg (f x) (Nat.mod_eq_of_lt (mem_range.mp hi))
    simp [dot,ite_mul,e,f]
  obtain ⟨a,b,_,t⟩ := alternating_bound (d+1) F
  refine ⟨T,B,⟨a,b,fun _ _ h => (h rfl).elim,t⟩,?_⟩
  intro x
  constructor
  · rintro ⟨g,u,rfl⟩
    obtain ⟨a,rfl⟩ : ∃ a, δ ℤ a = g := u
    exact ⟨_,eq a⟩
  rintro ⟨y,rfl⟩
  let a := fun i : X _⦋d⦌ => if h : i ∈ T then y ⟨i,h⟩ else 0
  refine ⟨δ ℤ a,⟨a,rfl⟩,?_⟩
  rw [eq]
  congr 1
  funext i
  simp [a,i.property]

lemma incident_bound [DecidableEq J] {S : Finset (X _⦋m⦌)} {B : Matrix S J ℤ} (e : Incidence S d B)
    (s : Fin n → S) (c : J → Option (Fin n)) :
    (minor B s c).det.natAbs ≤ (slots d)^n := by
  cases n with
  | zero => simp
  | succ n =>
    have t := compressed_bound (Nat.succ_pos n) (Nat.zero_le _) _ e.rows s c (.inl rfl)
    rw [Nat.cast_zero,zero_pow (by omega),sub_zero] at t
    rw [←Int.natCast_natAbs] at t; exact_mod_cast t

end Front

end CapVolume
