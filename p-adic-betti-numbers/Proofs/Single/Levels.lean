module

public import Proofs.Single.Heis

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {p s : ℕ} [hp : Fact p.Prime]

abbrev Resid (p s : ℕ) := ZMod (p^s)
abbrev Layer (p s : ℕ) := Heis (Resid p s)

theorem reduce_zero {i : ℕ} (hi : i ≤ s) (x : Resid p s) :
    (p : Resid p s)^i ∣ x ↔ ZMod.castHom (Nat.pow_dvd_pow p hi) (Resid p i) x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  intro h
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val x,← Nat.cast_pow]
  exact Nat.cast_dvd_cast h

theorem solve_step {i : ℕ} (hi : i+1 ≤ s) {a b : Resid p s}
    (ha : ¬ (p : Resid p s)^(i+1) ∣ a) (hb : (p : Resid p s)^i ∣ b) :
    ∃ c, b = a*c := by
  obtain ⟨k,_,he⟩ := (Nat.dvd_prime_pow hp.out).mp (Nat.gcd_dvd_right a.val (p^s))
  have hk : k ≤ i := by
    by_contra! h
    apply ha
    rw [reduce_zero hi,← ZMod.natCast_zmod_val a,map_natCast,ZMod.natCast_eq_zero_iff]
    exact (Nat.pow_dvd_pow p h).trans (he ▸ Nat.gcd_dvd_left a.val (p^s))
  have hd : a ∣ (p : Resid p s)^k := by
    refine ⟨a⁻¹,?_⟩
    rw [ZMod.mul_inv_eq_gcd,he,Nat.cast_pow]
  exact hd.trans ((pow_dvd_pow _ hk).trans hb)

theorem difference {i a b : ℕ} (hi : i ≤ s) (ha : a < p^i) (hb : b < p^i) (ne : a ≠ b) :
    ¬ (p : Resid p s)^i ∣ (a:Resid p s)-b := by
  rw [reduce_zero hi,map_sub,map_natCast,map_natCast,sub_eq_zero]
  intro h
  have e := congrArg ZMod.val h
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at e
  exact ne e

theorem digit_unit {a b : ℕ} (ha : a < p) (hb : b < p) (ne : a ≠ b) :
    IsUnit ((a:Resid p s)-b) := by
  by_cases h : s = 0
  · subst s; change IsUnit ((a : ZMod 1) - b); rw [Subsingleton.elim ((a:ZMod 1)-b) 1]; exact isUnit_one
  have hc : ¬ (p:Resid p s)^(0+1) ∣ (a:Resid p s)-b :=
    difference (by omega) (by simpa) (by simpa) ne
  obtain ⟨u,hu⟩ := solve_step (by omega) hc (show (p:Resid p s)^0 ∣ 1 by simp)
  exact isUnit_iff_exists_inv.mpr ⟨u,hu.symm⟩

end PadicBetti.Single
