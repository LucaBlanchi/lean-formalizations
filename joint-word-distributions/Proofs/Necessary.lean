module
public import Proofs.Inputs

@[expose] public section
noncomputable section
namespace WordTests
open Finset Function
open scoped Classical

variable {G H Q : Type} [Group G] [Group H] [Group Q] [Finite G] [Finite H] [Finite Q]
variable {s r : ℕ}

def bound (G : Type) := (Nat.card G).divisors.card - 1

theorem recover (same : Nat.card G = Nat.card H)
    (test : ∀ s ≤ bound G, ∀ w : Words s r, prob G w = prob H w)
    (vis : Visible r Q) : epis G Q = epis H Q := by
  let := Fintype.ofFinite (Subgroup G)
  let := Fintype.ofFinite (Subgroup H)
  let D := (Nat.card G).divisors.erase (Nat.card G)
  have miss : Nat.card G ∉ D := notMem_erase _ _
  have dc : D.card = bound G :=
    card_erase_of_mem (Nat.mem_divisors.mpr ⟨dvd_refl _,Nat.card_pos.ne'⟩)
  have eq (s : ℕ) (hs : s ≤ D.card) :
      series (weight (fun K : Subgroup G => score r Q K)) (fun K => Nat.card K) s =
      series (weight (fun K : Subgroup H => score r Q K)) (fun K => Nat.card K) s := by
    rw [← exponential,← exponential,finite_statistic (test s (hs.trans_eq dc)) vis]
    simp [power,same]
  have hg := Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv
  have hh := Nat.card_congr (Subgroup.topEquiv (G := H)).toEquiv
  have h := leading D (fun K : Subgroup G => Nat.card K) (fun K : Subgroup H => Nat.card K)
    ⊤ ⊤ (hg.trans (same.trans hh.symm)) (hg.symm ▸ miss) _ _
    (fun K ne _ => mem_erase.mpr ⟨fun e => ne (to_top K e),
      Nat.mem_divisors.mpr ⟨K.card_subgroup_dvd_card,Nat.card_pos.ne'⟩⟩)
    (fun K ne _ => by
      unfold D; rw [same]
      exact mem_erase.mpr ⟨fun e => ne (to_top K e),
        Nat.mem_divisors.mpr ⟨K.card_subgroup_dvd_card,Nat.card_pos.ne'⟩⟩) eq
  rw [top_weight,top_weight,score,score,show power r G = power r H by simp [power,same]] at h
  exact_mod_cast (div_left_inj' (power_pos r H).ne').mp h

theorem prob_variable (G : Type) [Group G] [Finite G] (r : ℕ) (hr : 0 < r) :
    prob G (fun _ : Fin r => FreeGroup.of (0 : Fin 1)) = 1 / Nat.card G := by
  classical
  rw [← avg_δ]
  apply avg_equiv (Equiv.funUnique _ _)
  intro x
  have h : lift r (FreeGroup.lift x) (fun _ => FreeGroup.of (0 : Fin 1)) = 1 ↔ x 0 = 1 := by
    constructor
    · intro he
      have hh := congrFun he ⟨0,hr⟩
      change FreeGroup.lift x (FreeGroup.of 0) = 1 at hh
      simpa using hh
    · intro he
      ext k
      exact FreeGroup.lift_apply_of.trans he
  change δ _ = δ (x 0)
  unfold δ; split_ifs <;> first | rfl | tauto

theorem order_eq (hr : 0 < r) (test : ∀ w : Words 1 r, prob G w = prob H w) :
    Nat.card G = Nat.card H := by
  have h := test (fun _ => FreeGroup.of 0)
  rw [prob_variable _ _ hr,prob_variable _ _ hr] at h
  simpa using h

end WordTests
