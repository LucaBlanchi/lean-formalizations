module

public import Proofs.Projection

@[expose] public noncomputable section

namespace NonNormalTower

open Classical

variable {B Q X Y : Type} [Group B] [Group Q] {p : ℕ}

abbrev Motion (B X : Type) [Group B] := B →* Equiv.Perm X

def relation (α : Motion B X) : Setoid X where
  r x y := ∃ g, α g x = y
  iseqv := by
    refine ⟨fun x => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro x _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by simp⟩
    · rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h*g, by simp⟩

abbrev Orbits (α : Motion B X) := Quotient (relation α)

def cls (α : Motion B X) (x : X) : Orbits α := Quotient.mk _ x

lemma same_iff (α : Motion B X) (x y : X) :
    cls α x = cls α y ↔ ∃ g, α g x = y := Quotient.eq

@[simp] lemma cls_move (α : Motion B X) (g : B) (x : X) : cls α (α g x) = cls α x :=
  ((same_iff _ _ _).mpr ⟨g,rfl⟩).symm

@[simp] lemma cls_out {α : Motion B X} (u : Orbits α) : cls α u.out = u := u.out_eq

def rank (p : ℕ) (φ : Height B) (α : Motion B X) (x : X) : ℕ :=
  sInf {j : ℕ | ∃ g, α g x = x ∧ ht φ g = (p : ℤ)^j}

lemma rank_eq [Fact p.Prime] {φ : Height B} {α : Motion B X} {x : X} {k : ℕ}
    (h : ∃ g, α g x = x ∧ ht φ g = (p : ℤ)^k)
    (hd : ∀ g, α g x = x → (p : ℤ)^k ∣ ht φ g) : rank p φ α x = k := by
  apply le_antisymm (Nat.sInf_le h)
  apply le_csInf (show {j : ℕ | ∃ g, α g x = x ∧ ht φ g = (p : ℤ)^j}.Nonempty from ⟨k,h⟩)
  rintro j ⟨g,hg,hg'⟩
  apply pow_index (p := p)
  rw [← hg']; exact hd _ hg

lemma rank_move (p : ℕ) (φ : Height B) (α : Motion B X) (g : B) (x : X) :
    rank p φ α (α g x) = rank p φ α x := by
  unfold rank
  congr 1
  ext j
  constructor
  · rintro ⟨b,hb,hb'⟩
    exact ⟨g⁻¹*b*g, by simp [hb], by rw [ht_mul, ht_mul, ht_inv, hb']; ring⟩
  · rintro ⟨b,hb,hb'⟩
    exact ⟨g*b*g⁻¹, by simp [hb], by rw [ht_mul, ht_mul, ht_inv, hb']; ring⟩

def contribution (p : ℕ) (b : Bool) (φ : Height B) (α : Motion B X) [Finite X] : ℕ :=
  letI := Fintype.ofFinite (Orbits α)
  ∏ u : Orbits α, unitPart p b (rank p φ α u.out)

def base (ρ : B →* Q) : Motion B Q := (MulAction.toPermHom Q Q : Q →* Equiv.Perm Q).comp ρ

@[simp] lemma base_app (ρ : B →* Q) (g : B) (x : Q) : base ρ g x = ρ g*x := rfl

lemma rank_base (p : ℕ) (φ : Height B) (ρ : B →* Q) (x : Q) :
    rank p φ (base ρ) x = level p φ ρ := by
  simp [rank,level]

lemma contribution_base (p : ℕ) (b : Bool) (φ : Height B) (ρ : B →* Q) [Finite Q] :
    contribution p b φ (base ρ) =
      unitPart p b (level p φ ρ) ^ Nat.card (Orbits (base ρ)) := by
  unfold contribution
  let := Fintype.ofFinite (Orbits (base ρ))
  simp [rank_base, Nat.card_eq_fintype_card]

end NonNormalTower
