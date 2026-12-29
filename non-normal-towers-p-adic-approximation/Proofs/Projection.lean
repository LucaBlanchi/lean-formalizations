module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.PGroup
public import Proofs.Limits

/- Determine the exponent of the stable letter in the stabilizer
without choosing generators for subgroups of a Baumslag–Solitar group. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical

variable {B Q : Type} [Group B] [Group Q] {p : ℕ}

abbrev Height (B : Type) [Group B] := B →* Multiplicative ℤ

def ht (φ : Height B) (b : B) : ℤ := Multiplicative.toAdd (φ b)

@[simp] lemma ht_mul (φ : Height B) (a b : B) : ht φ (a*b) = ht φ a + ht φ b := by
  rw [ht, map_mul]; rfl

@[simp] lemma ht_inv (φ : Height B) (a : B) : ht φ a⁻¹ = -ht φ a := by
  rw [ht, map_inv]; rfl

@[simp] lemma ht_zpow (φ : Height B) (a : B) (n : ℤ) : ht φ (a^n) = n*ht φ a := by
  rw [ht, map_zpow]
  exact smul_eq_mul n _

@[simp] lemma ht_pow (φ : Height B) (a : B) (n : ℕ) : ht φ (a^n) = n*ht φ a := by
  simpa only [zpow_natCast] using ht_zpow φ a (n : ℤ)

def level (p : ℕ) (φ : Height B) (ρ : B →* Q) : ℕ :=
  sInf {k : ℕ | ∃ g, ρ g = 1 ∧ ht φ g = (p : ℤ)^k}

structure ExactLevel (p : ℕ) (φ : Height B) (ρ : B →* Q) (k : ℕ) : Prop where
  attains : ∃ g, ρ g = 1 ∧ ht φ g = (p : ℤ)^k
  divides : ∀ g, ρ g = 1 → (p : ℤ)^k ∣ ht φ g

lemma pospow [hp : Fact p.Prime] (k : ℕ) : 0 < (p : ℤ)^k :=
  pow_pos (by exact_mod_cast hp.out.pos) _

def threshold (p : ℕ) (φ : Height B) (H : Subgroup B) : ℕ :=
  sInf {j : ℕ | ∃ g ∈ H, ht φ g = (p : ℤ)^j}

theorem subgroup_height [hp : Fact p.Prime] {φ : Height B} (hφ : Function.Surjective φ)
    (H : Subgroup B) (hq : ∀ g : B, ∃ n : ℕ, g^(p^n) ∈ H) :
    (∃ g ∈ H, ht φ g = (p : ℤ)^(threshold p φ H)) ∧
    ∀ g ∈ H, (p : ℤ)^(threshold p φ H) ∣ ht φ g := by
  let k := threshold p φ H
  have hx : ∃ g, g ∈ H ∧ ht φ g = (p : ℤ)^k := by
    apply Nat.sInf_mem (s := {j : ℕ | ∃ g, g ∈ H ∧ ht φ g = (p : ℤ)^j})
    obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd 1)
    obtain ⟨m, hm⟩ := hq g
    have hh : ht φ g = 1 := by rw [ht, hg]; rfl
    exact ⟨m, g^(p^m), hm, by rw [ht_pow,hh,mul_one,Nat.cast_pow]⟩
  refine ⟨hx, ?_⟩
  intro b hb
  obtain ⟨g,hg,hg'⟩ := hx
  let x := ht φ b
  let y := (p : ℤ)^k
  have hd : x.gcd y ∣ p^k := by
    have := Int.gcd_dvd_right x ((p : ℤ)^k)
    exact_mod_cast this
  obtain ⟨j,hj,hgj⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  have hkj : k ≤ j := by
    apply Nat.sInf_le (s := {j : ℕ | ∃ g, g ∈ H ∧ ht φ g = (p : ℤ)^j})
    refine ⟨b^(x.gcdA y) * g^(x.gcdB y), H.mul_mem (H.zpow_mem hb _) (H.zpow_mem hg _), ?_⟩
    rw [ht_mul, ht_zpow, ht_zpow, hg']
    have e := Int.gcd_eq_gcd_ab x y
    rw [hgj, Nat.cast_pow] at e
    simpa only [mul_comm, x, y] using e.symm
  have := Int.gcd_dvd_left x y
  rw [hgj, Nat.cast_pow, le_antisymm hj hkj] at this
  exact this

theorem exact_level [hp : Fact p.Prime] {φ : Height B} (hφ : Function.Surjective φ)
    (ρ : B →* Q) (hq : IsPGroup p Q) : ExactLevel p φ ρ (level p φ ρ) := by
  have h := subgroup_height (p := p) hφ ρ.ker (by
    intro g
    obtain ⟨n,hn⟩ := hq (ρ g)
    exact ⟨n,by rw [MonoidHom.mem_ker,map_pow,hn]⟩)
  exact ⟨h.1,h.2⟩

lemma pow_index [hp : Fact p.Prime] {k l : ℕ} (h : (p : ℤ)^k ∣ (p : ℤ)^l) : k ≤ l := by
  have h' : p^k ∣ p^l := by exact_mod_cast h
  exact (pow_le_pow_iff_right₀ hp.out.one_lt).mp (Nat.le_of_dvd (pow_pos hp.out.pos _) h')

end NonNormalTower
