module

public import Proofs.Residual

/- The t-edge component of the cellular boundary on the universal cover
already detects every finitely supported nonzero 2-chain. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Monoid Mapping

variable {p : ℕ} [hp : Fact p.Prime]

def circle (p : ℕ) (i : Roles p) : GroupAt p :=
  CoprodI.of (M := Factors p) (i := i) (x (magnitude p i))

lemma infinite_circle (p : ℕ) [Fact p.Prime] (i : Roles p) (z : ℤ)
    (hz : circle p i ^ z = 1) : z = 0 := by
  by_contra hn
  obtain ⟨n,h⟩ := find_modulus hn p
  apply h
  have he : x (magnitude p i)^z = 1 := by
    apply CoprodI.of_injective (M := Factors p) (i := i)
    rw [map_zpow,map_one]
    exact hz
  have ha := affine_x n (mag_coprime p i) z 0
  rw [he,map_one,Equiv.Perm.one_apply,add_zero] at ha
  exact ha.symm

def stepCircle (p : ℕ) (i : Roles p) := circle p i ^ magnitude p i

lemma infinite_step (p : ℕ) [Fact p.Prime] (i : Roles p) (g : GroupAt p) :
    Function.Injective (fun n : ℕ => stepCircle p i ^ n * g) := by
  intro n m h
  have e := infinite_circle p i ((magnitude p i : ℤ)*(n:ℤ)-(magnitude p i : ℤ)*(m:ℤ))
  have he : (magnitude p i : ℤ)*(n:ℤ)-(magnitude p i : ℤ)*(m:ℤ) = 0 := by
    apply e
    rw [zpow_sub, zpow_mul, zpow_mul, zpow_natCast,zpow_natCast,zpow_natCast,
      mul_inv_eq_one]
    exact mul_right_cancel h
  have hn : (magnitude p i) * n = (magnitude p i)*m := by exact_mod_cast sub_eq_zero.mp he
  exact Nat.eq_of_mul_eq_mul_left (mag_pos p i) hn

theorem acyclic_proof (p : ℕ) [Fact p.Prime]
    (c : ∀ _i : Roles p, GroupAt p → ℤ)
    (hs : ∀ i, (Function.support (c i)).Finite)
    (hc : ∀ i g, c i (stepCircle p i*g) - c i g = 0) : c = 0 := by
  funext i g
  change c i g = 0
  by_contra hg
  have he (n : ℕ) : c i ((stepCircle p i)^n * g) = c i g := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,sub_eq_zero.mp (hc i _),ih]
  have hi := Set.infinite_range_of_injective (infinite_step p i g)
  apply hi
  apply (hs i).subset
  rintro _ ⟨n,rfl⟩
  exact fun h => hg ((he n).symm.trans h)

end NonNormalTower
