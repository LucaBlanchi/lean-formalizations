module

public import Proofs.Chain

@[expose] public section

namespace JSJLocal

open Monoid Equiv Set

variable {A X : Type} [Group A]

def fixedCosets (H : Subgroup (Free A)) : Set (Free A ⧸ H) :=
  {z | ∀ a : A, (Coprod.inl a : Free A) • z = z}

variable {ρ : Free A →* Perm X} {x : X}

theorem stab_iff (g h : Free A) :
    (g : Free A ⧸ stabilizer ρ x) = ↑h ↔ ρ g x = ρ h x := by
  rw [QuotientGroup.eq]
  change ρ (g⁻¹ * h) x = x ↔ _
  rw [← (ρ g).injective.eq_iff (a := ρ (g⁻¹ * h) x), ← Perm.mul_apply,
    ← map_mul, mul_inv_cancel_left, eq_comm]

def cosetMap (ρ : Free A →* Perm X) (x : X) : (Free A ⧸ stabilizer ρ x) → X :=
  Quotient.lift (fun g => ρ g x) (fun g h hg => (stab_iff g h).mp (Quotient.sound hg))

theorem coset_bij (hx : Cyclic ρ x) : Function.Bijective (cosetMap ρ x) := by
  constructor
  · intro y z
    induction y using QuotientGroup.induction_on with | _ g =>
      induction z using QuotientGroup.induction_on with | _ h =>
        exact (stab_iff g h).mpr
  · intro u
    obtain ⟨j, hj⟩ := hx u
    exact ⟨↑(shift A j), hj⟩

theorem coset_count (hx : Cyclic ρ x) :
    (fixedCosets (stabilizer ρ x)).ncard = (fixed ρ).ncard := by
  have H : ∀ z, z ∈ fixedCosets (stabilizer ρ x) ↔ cosetMap ρ x z ∈ fixed ρ := by
    intro z
    induction z using QuotientGroup.induction_on with | _ g =>
      change (∀ a : A, (↑((Coprod.inl a : Free A) * g) : Free A ⧸ stabilizer ρ x) = ↑g) ↔
        ∀ a : A, ρ (Coprod.inl a) (ρ g x) = ρ g x
      simp only [stab_iff, map_mul, Perm.mul_apply]
  refine ncard_congr (fun z _ => cosetMap ρ x z) (fun z => (H z).mp)
    (fun _ _ _ _ h₁ => (coset_bij hx).1 h₁) ?_
  intro y hy
  obtain ⟨z, rfl⟩ := (coset_bij hx).2 y
  exact ⟨z, (H z).mpr hy, rfl⟩

theorem good_stat {θ : ℝ} {H : Subgroup (Free A)} (h : Good θ H) :
    H.FiniteIndex ∧ (∀ z : Free A ⧸ H, ∃ n, (shift A n : Free A ⧸ H) = z) ∧
      θ * H.index < (fixedCosets H).ncard := by
  obtain ⟨X, hX, ρ, x, rfl, hx, hr⟩ := h
  let : Nonempty X := ⟨x⟩
  have he : (stabilizer ρ x).index = Nat.card X :=
    Nat.card_congr (Equiv.ofBijective _ (coset_bij hx))
  refine ⟨Subgroup.finiteIndex_iff.mpr (he ▸ Nat.card_pos.ne'), ?_, ?_⟩
  · intro z
    obtain ⟨n, hn⟩ := hx (cosetMap ρ x z)
    exact ⟨n, (coset_bij hx).1 hn⟩
  · rwa [he, coset_count hx]

theorem fixed_point_tower [Finite A] {θ : ℝ} (h : θ < 1) :
    ∃ H : ℕ → Subgroup (Free A), Antitone H ∧ (⨅ i, H i) = ⊥ ∧
      ∀ i, (H i).FiniteIndex ∧
        (∀ z : Free A ⧸ H i, ∃ n, (shift A n : Free A ⧸ H i) = z) ∧
        θ * (H i).index < (fixedCosets (H i)).ncard := by
  obtain ⟨H, hm, hi, hg⟩ := good_chain (A := A) h
  exact ⟨H, hm, hi, fun i => good_stat (hg i)⟩

end JSJLocal
