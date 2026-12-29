module

public import Proofs.Propagate

@[expose] public noncomputable section

namespace NonNormalTower.Mapping

open Classical

variable {p A : ℕ} [hp : Fact p.Prime] {Y : Type} {α : Motion (Bg A) Y}

abbrev Blocks (p : ℕ) {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) :=
  ∀ u : Orbits α, ZMod (modulus p α u)

def basis (p : ℕ) {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) (u : Orbits α) : Blocks p α :=
  Pi.single u 1

def vector (p : ℕ) {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) (y : Y) : Blocks p α :=
  A^coord p α y • basis p α (cls α y)

omit hp in
lemma power_one (p : ℕ) (u : Orbits α) (ha : 0 < A) :
    (A : ZMod (modulus p α u))^period p α u = 1 := by
  rw [← Nat.cast_pow, ← sub_eq_zero,← Nat.cast_one (R := ZMod (modulus p α u)),
      ← Nat.cast_sub (pow_pos ha _)]
  exact ZMod.natCast_self _

lemma vector_solve (h : HasPOrders p α) (ha : 0 < A) : Solves α (vector p α) := by
  have invariant (j : ℤ) (y : Y) : vector p α (α (x A^j) y) = vector p α y := by
    rw [vector, vector, cls_move,same_x h]
  constructor
  · intro y
    simpa only [zpow_natCast] using invariant A y
  · intro y
    have hi (j : ℕ) : vector p α (α ((x A)⁻¹ ^ j) y) = vector p α y := by
      simpa only [zpow_neg,zpow_natCast,inv_pow] using invariant (-(j:ℤ)) y
    simp only [hi, Finset.sum_const,Finset.card_range]
    rw [vector,vector,cls_move,← mul_smul,← pow_succ']
    funext u
    by_cases he : u = cls α y
    · subst u
      simp only [Pi.smul_apply,basis,Pi.single_eq_same,nsmul_eq_mul,Nat.cast_pow,mul_one]
      exact pow_eq_pow_of_modEq (next_t h y) (power_one p _ ha)
    · simp [basis,Pi.single_eq_of_ne he]

variable (h : HasPOrders p α) (hc : Nat.Coprime p A) (ha : 0 < A)
include h hc ha

lemma kills (u : Orbits α) : (modulus p α u : ℤ) • gen α u.out = 0 := by
  rw [modulus,Nat.cast_sub (pow_pos ha _),Nat.cast_one,sub_smul,one_smul,natCast_zsmul]
  exact sub_eq_zero.mpr ((gen_solves α).period_value h hc u)

def decode (h : HasPOrders p α) (hc : Nat.Coprime p A) (ha : 0 < A) (u : Orbits α) :
    ZMod (modulus p α u) →+ Cellular α :=
  ZMod.lift _ ⟨zmultiplesHom _ (gen α u.out),kills h hc ha u⟩

lemma decode_int (u : Orbits α) (j : ℤ) :
    decode h hc ha u j = j • gen α u.out :=
  ZMod.lift_coe _ _ _

lemma decode_one (u : Orbits α) :
    decode h hc ha u 1 = gen α u.out := by simpa using decode_int h hc ha u 1

end NonNormalTower.Mapping
