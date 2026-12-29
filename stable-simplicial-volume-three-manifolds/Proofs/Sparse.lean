module

public import Proofs.Permutations
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace JSJLocal

open Monoid Equiv Set

variable {A X Y : Type} [Group A]

def fixed (ρ : Free A →* Perm X) : Set X := {x | ∀ a : A, ρ (Coprod.inl a) x = x}

/-- Every sufficiently large cycle admits an action of the finite factor
moving only boundedly many points and separating a chosen group element. -/
theorem sparse [Finite A] {g : Free A} (hg : g ≠ 1) :
    ∃ B C : ℕ, ∀ N > B, ∃ (ρ : Free A →* Perm (ZMod N)) (x : ZMod N),
      ρ g x ≠ x ∧ (∀ n y, ρ (shift A n) y = (n : ZMod N) + y) ∧
      N ≤ (fixed ρ).ncard + C := by
  obtain ⟨S, hs, h1, hgs, ha, hp⟩ := finite_test g
  obtain ⟨B, hb⟩ := labels_mod hs
  let : Fintype S := hs.fintype
  refine ⟨B, Nat.card S, fun N hN => ?_⟩
  let : NeZero N := ⟨(Nat.zero_lt_of_lt hN).ne'⟩
  obtain ⟨ℓ, hi, hℓ⟩ := hb N hN
  let ρ := act ha ℓ hi
  refine ⟨ρ, ℓ 1, ?_, act_shift ha ℓ hi, ?_⟩
  · have H : ρ g (ℓ 1) = ℓ g :=
      hp _ ρ ℓ (act_on ha ℓ hi) (fun x _ => by rw [hℓ]; simpa using act_shift ha ℓ hi 1 (ℓ x))
    rw [H]
    exact fun h => hg (hi hgs h1 h)
  · have hfix : (range (labels ℓ hi))ᶜ ⊆ fixed ρ :=
      fun x hx a => act_off ha ℓ hi a x hx
    have H := ncard_compl_add_ncard (range (labels ℓ hi))
    rw [ncard_range_of_injective (labels ℓ hi).injective, Nat.card_zmod] at H
    exact H.ge.trans (Nat.add_le_add_right (ncard_le_ncard hfix) _)

def parallel (ρ : Free A →* Perm X) (σ : Free A →* Perm Y) :
    Free A →* Perm (X × Y) where
  toFun g := (ρ g).prodCongr (σ g)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem fixed_parallel (ρ : Free A →* Perm X) (σ : Free A →* Perm Y) :
    fixed (parallel ρ σ) = fixed ρ ×ˢ fixed σ := by
  ext p
  constructor
  · intro h
    exact ⟨fun a => congrArg Prod.fst (h a), fun a => congrArg Prod.snd (h a)⟩
  · intro h a
    exact Prod.ext (h.1 a) (h.2 a)

def Cyclic (ρ : Free A →* Perm X) (x : X) := ∀ y, ∃ j, ρ (shift A j) x = y

theorem shift_zpow (j : ℤ) : shift A j = (shift A 1) ^ j := by
  induction j using Int.inductionOn' (b := 0) with
  | zero => rw [shift_zero, zpow_zero]
  | succ k _ ih => rw [shift_add, ih, zpow_add, zpow_one]
  | pred k _ ih => rw [sub_eq_add_neg, shift_add, ih, shift_neg, zpow_add, zpow_neg, zpow_one]

theorem cyclic_parallel {ρ : Free A →* Perm X} {x : X} (hx : Cyclic ρ x)
    {N : ℕ} [NeZero N] (hN : ρ (shift A N) = ρ (shift A 1))
    {σ : Free A →* Perm (ZMod N)} (hs : ∀ j y, σ (shift A j) y = (j : ZMod N) + y)
    (b : ZMod N) : Cyclic (parallel ρ σ) (x, b) := by
  rintro ⟨u, v⟩
  let r : ℤ := (v - b).val
  obtain ⟨k, hk⟩ := hx u
  have H : ∀ i : ℤ, ρ (shift A (N * i)) = ρ (shift A i) := by
    intro i
    rw [shift_zpow, map_zpow, zpow_mul, ← map_zpow, ← shift_zpow, hN]
    conv_rhs => rw [shift_zpow, map_zpow]
  refine ⟨r + N * (k-r), Prod.ext ?_ ?_⟩
  · change ρ (shift A _) x = u
    rw [shift_add, map_mul, H, ← map_mul, ← shift_add, add_sub_cancel, hk]
  · change σ (shift A _) b = v
    rw [hs]
    simp [r]

end JSJLocal
