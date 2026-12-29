module

public import Proofs.StarDiff
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers Classical
variable {X T Q H K : Type} [Group Q] [Group H] [Field K]
variable [Fintype X] [Fintype T] (S : Set (Expr X T)) [Fintype S]
    (ρ : T → Q) [Fintype Q] [Fintype H] (α : Source S →* H) (π : H →* Q)

theorem star_betti [NeZero (Fintype.card Q : K)] [NeZero (Fintype.card π.ker : K)]
    (h₀ : ∀ f : X → K, f ∈ Expr.sol S (fun _ => (1:Module.End K K)))
    (hρ : Function.Surjective (FreeGroup.lift ρ)) (hα : Function.Surjective α)
    (hπ : Function.Surjective π) (hc : π.comp α = toFirst S ρ)
    (hl : ∀ i, π.ker ≤ (α.comp (leaf (word S) i)).range) :
    bettiOne K α.ker + Fintype.card H + Fintype.card (Row S) * Fintype.card H +
        Fintype.card X * Fintype.card Q =
      Fintype.card (Alphabet S) * Fintype.card H + 1 +
        Fintype.card (Row S) * Fintype.card Q + Module.finrank K (Expr.sol S (Expr.trans K ρ)) := by
  have E := price (K:=K) (word S) α π hπ hl
  have hv : π ∘ marking (rel (word S)) α = tag S ρ :=
    (congrArg (marking (rel (word S))) hc).trans (toFirst_eq S ρ)
  rw [hv,rows_range] at E
  have h : bettiOne K α.ker + Fintype.card H +
      Module.finrank K (LinearMap.range (jac K (marking (rel (word S)) α) (rel (word S)))) =
      Fintype.card (Alphabet S) * Fintype.card H + 1 := betti (rel (word S)) α K hα
  have h' := (rows S ρ K).finrank_range_add_finrank_ker
  rw [rows_ker S ρ h₀ hρ,size] at h'
  omega

theorem star_mod [NeZero (Fintype.card Q : K)] [NeZero (Fintype.card π.ker : K)]
    (h₀ : ∀ f : X → K, f ∈ Expr.sol S (fun _ => (1:Module.End K K)))
    (hρ : Function.Surjective (FreeGroup.lift ρ)) (hα : Function.Surjective α)
    (hπ : Function.Surjective π) (hc : π.comp α = toFirst S ρ)
    (hl : ∀ i, π.ker ≤ (α.comp (leaf (word S) i)).range)
    {m : ℕ} (hm : m ∣ Fintype.card Q) :
    (bettiOne K α.ker : ZMod m) = 1 + (Module.finrank K (Expr.sol S (Expr.trans K ρ)) : ZMod m) := by
  have e := congrArg (fun n : ℕ => (n : ZMod m)) (star_betti S ρ α π h₀ hρ hα hπ hc hl)
  have he := Subgroup.card_dvd_of_surjective π hπ
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff _ _).mpr hm,(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hm he),
    mul_zero,add_zero,zero_add] using e

end PadicBetti.Power
