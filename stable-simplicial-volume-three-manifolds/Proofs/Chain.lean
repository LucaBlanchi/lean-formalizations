module

public import Proofs.Sparse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace JSJLocal

open Monoid Equiv Set

variable {A X : Type} [Group A]

def stabilizer (ρ : Free A →* Perm X) (x : X) : Subgroup (Free A) where
  carrier := {g | ρ g x = x}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change ρ g x = x at hg
    change ρ h x = x at hh
    change ρ (g * h) x = x
    rw [map_mul, Perm.mul_apply, hh, hg]
  inv_mem' {g} hg := by
    change ρ g x = x at hg
    change ρ g⁻¹ x = x
    apply (ρ g).injective
    rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, hg]
    rfl

def Good (θ : ℝ) (H : Subgroup (Free A)) : Prop :=
  ∃ (X : Type) (_ : Finite X) (ρ : Free A →* Perm X) (x : X),
    H = stabilizer ρ x ∧ Cyclic ρ x ∧ θ * Nat.card X < (fixed ρ).ncard

variable {θ : ℝ}

theorem top_good (h : θ < 1) : Good (A := A) θ ⊤ := by
  let ρ := (1 : Free A →* Perm Unit)
  refine ⟨Unit, inferInstance, ρ, (), ?_, fun _ => ⟨0, Subsingleton.elim _ _⟩, ?_⟩
  · ext g
    exact iff_of_true trivial (show ρ g () = () from Subsingleton.elim _ _)
  · have hh : fixed ρ = univ := eq_univ_of_forall (fun _ _ => Subsingleton.elim _ _)
    simpa [hh] using h

theorem large_modulus {ρ : Free A →* Perm X} [Finite X] (z : ℝ) (B : ℕ) :
    ∃ N : ℕ, B < N ∧ z < N ∧ ρ (shift A N) = ρ (shift A 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt z
  let T := ρ (shift A 1)
  let N := orderOf T * (B + k) + 1
  have H := Nat.le_mul_of_pos_left (B+k) (orderOf_pos T)
  refine ⟨N, by unfold N; omega, hk.trans (Nat.cast_lt.mpr (by unfold N; omega)), ?_⟩
  rw [shift_zpow, map_zpow, zpow_natCast]
  change T ^ (orderOf T * (B+k) + 1) = T
  rw [pow_succ, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]

theorem refine_action [Finite A] {H : Subgroup (Free A)} (h : Good θ H)
    {g : Free A} (hg : g ≠ 1) :
    ∃ K : Subgroup (Free A), Good θ K ∧ K ≤ H ∧ g ∉ K := by
  obtain ⟨X, hX, ρ, x, rfl, hx, hr⟩ := h
  obtain ⟨B, C, hs⟩ := sparse hg
  let D := ((fixed ρ).ncard : ℝ)
  let ε := D - θ * Nat.card X
  have he : 0 < ε := sub_pos.mpr hr
  obtain ⟨N, hN, hz, ht⟩ := large_modulus (ρ := ρ) (D * C / ε) B
  let : NeZero N := ⟨(Nat.zero_lt_of_lt hN).ne'⟩
  obtain ⟨σ, b, hm, hy, hfix⟩ := hs N hN
  refine ⟨stabilizer (parallel ρ σ) (x,b), ⟨X × ZMod N, inferInstance, parallel ρ σ, (x,b),
    rfl, cyclic_parallel hx ht hy _, ?_⟩, fun a ha => congrArg Prod.fst ha, fun ha => hm
      (congrArg Prod.snd ha)⟩
  rw [fixed_parallel, ncard_prod, Nat.card_prod, Nat.card_zmod, Nat.cast_mul, Nat.cast_mul]
  have h1 := (div_lt_iff₀ he).mp hz
  have h2 : (N : ℝ) ≤ (fixed σ).ncard + (C : ℝ) := by exact_mod_cast hfix
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ D from Nat.cast_nonneg _)
  unfold ε D at *
  linarith

theorem good_chain [Finite A] (h : θ < 1) :
    ∃ H : ℕ → Subgroup (Free A), Antitone H ∧ (⨅ i, H i) = ⊥ ∧ ∀ i, Good θ (H i) := by
  classical
  let : Countable (Free A) := free_countable
  obtain ⟨enum, he⟩ := exists_surjective_nat (Free A)
  let C := {H : Subgroup (Free A) // Good θ H}
  have step : ∀ i, ∀ H : C, ∃ K : C, K.val ≤ H.val ∧ (enum i ≠ 1 → enum i ∉ K.val) := by
    intro i H
    by_cases hg : enum i = 1
    · exact ⟨H, le_rfl, fun hne => False.elim (hne hg)⟩
    obtain ⟨K, hK, hle, hne⟩ := refine_action H.property hg
    exact ⟨⟨K,hK⟩, hle, fun _ => hne⟩
  choose next hnext using step
  let H : ℕ → C := Nat.rec ⟨⊤, top_good h⟩ next
  refine ⟨fun i => (H i).val, antitone_nat_of_succ_le (fun i => (hnext i (H i)).1),
    eq_bot_iff.mpr ?_, fun i => (H i).property⟩
  intro g hg
  obtain ⟨i, rfl⟩ := he g
  exact by_contra fun hne => (hnext i (H i)).2 hne ((Subgroup.mem_iInf.mp hg) (i+1))

end JSJLocal
