module
public import Proofs.Pencil.Classes
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

theorem power_balance (n : ℕ) (hn : 7 ≤ n) :
    n.choose 2 * 3 + 1 = (n^2-3*n-16)/2 + (n^2+9) := by
  have ha := twice_choose n
  have h : 3*n+16 ≤ n^2 := by nlinarith
  rw [← Nat.sub_add_eq]
  simp only [sq] at *
  omega

theorem two_ne {p : ℕ} (h : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have : NeZero p := ⟨by omega⟩
  have hu : ((2 : ℕ) : ZMod p).val = 2 := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  intro e
  simp [e] at hu

theorem type_count {p : ℕ} [Fact p.Prime] (h : 5 ≤ p) (hr : 7 ≤ 2*r+1) :
    let n := 2*r+1
    (p-(n+12)) * p^((n^2-3*n-16)/2) ≤ p * Nat.card (Types (ZMod p) r) := by
  intro n
  have hr' : 1 ≤ r := by omega
  have hb := class_bound (K := ZMod p) (r := r) (fun b =>
    iso_carries (two_ne h) (b.property.nondeg hr') ((rep_clean (cls b)).nondeg hr') (rep_iso b).some)
  have hc := (clean_count hr' (K := ZMod p) (by rw [Nat.card_zmod]; omega)).trans hb
  replace hc := Nat.mul_le_mul_right p hc
  rw [family_size,Nat.card_zmod,mul_assoc _ (p^_) p,← pow_succ,power_balance _ hr,pow_add] at hc
  apply (Nat.mul_le_mul_right_iff (show 0 < p ^ (n^2+9) from pow_pos (by omega) _)).mp
  unfold n
  convert hc using 1 <;> ring

end WordTests.Pencil

namespace WordTests
open Pencil Module
/-- Theorem B with a finite error term. One bijection per pair of groups
works simultaneously for all arities and both outputs. -/
theorem conclusion (n p : ℕ) (hn : Odd n) (hn7 : 7 ≤ n) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ (I : Type) (_ : Finite I) (G : I → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Finite (G i)),
      (p - (n+12)) * p ^ ((n^2-3*n-16)/2) ≤ p * Nat.card I ∧
      (∀ i, Nat.card (G i) = p^(n+3) ∧ commutator (G i) = Subgroup.center (G i) ∧
        Nat.card (Subgroup.center (G i)) = p^3 ∧ ∀ g : G i, g^p = 1) ∧
      (∀ i j, (G i ≃* G j) → i = j) ∧
      (∀ i j, ∃ e : G i ≃ G j, SamePairs e) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,rfl⟩ := hn
  let I := Types (ZMod p) r
  let G (i : I) := Box (rep i)
  refine ⟨I,inferInstance,G,fun _ => inferInstance,fun _ => inferInstance,
    type_count hp5 hn7,?_,distinct,fun i j => (rep_clean i).matches (rep_clean j)⟩
  intro i
  have hh := rep_clean i
  have hr : 1 ≤ r := by omega
  have ht : Nat.card (Dual (ZMod p) (Three (ZMod p))) = p^3 := by
    rw [card_space (ZMod p),Nat.card_zmod,rank_dual]; simp [Three]
  refine ⟨?_,derived (two_ne hp5) (hh.nondeg hr) (hh.full hr),?_,?_⟩
  · rw [Nat.card_congr (coords _),Nat.card_prod,ht,card_space (ZMod p) (Space _ _),space_dim,
      Nat.card_zmod,pow_add p (2*r+1) 3]
  · exact (Nat.card_congr (centreEquiv (two_ne hp5) (hh.nondeg hr))).trans ht
  intro g
  rw [pow_box]
  simp [← Nat.cast_smul_eq_nsmul (ZMod p)]
  rfl

end WordTests
