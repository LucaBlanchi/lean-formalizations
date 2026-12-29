module
public import Proofs.Disagree
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical

variable {X : Type} [Fintype X]

def dist (g h : Perm X) : ℝ := (hammingDist g h : ℝ) / Fintype.card X

namespace Clock
variable (D : Clock)

def base (x : D.X) := D.q*x + if 0 ≤ D.q then (0 : D.X) else D.q

theorem low (x : D.X) (l : x.val + D.Q < D.N) : D.digit (x+D.Q) = D.digit x := by
  unfold digit
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt D.large]; exact l),
    ZMod.val_natCast_of_lt D.large,Nat.cast_add,ZMod.natCast_self,add_zero]

theorem detect (p : D.Space) (h : (D.T*D.A) p ≠ (D.A^D.q*D.T) p) :
    D.N ≤ (D.base p.1).val + D.Q := by
  by_contra! hn
  apply h
  apply local_eq
  have hh := D.low _ hn
  by_cases e : 0 ≤ D.q
  · have eq : (D.Q : D.X) = D.q := by
      simpa using congrArg (Int.cast : ℤ → D.X) (show (D.Q : ℤ) = D.q by simp [Q,abs_of_nonneg e])
    simpa [base,e,eq] using hh
  have eq : (D.Q : D.X) = -(D.q : D.X) := by
    have := congrArg (Int.cast : ℤ → D.X) (show (D.Q : ℤ) = -D.q by simp [Q,abs_of_neg (not_le.mp e)])
    simpa using this
  simpa [base,e,eq] using hh.symm

theorem local_bound : dist (D.T*D.A) (D.A^D.q*D.T) ≤ (D.Q : ℝ) / D.N := by
  let _ : DecidableEq D.Space := fun a b => Classical.propDecidable (a = b)
  have h : hammingDist (D.T*D.A : Perm D.Space) (D.A^D.q*D.T : Perm D.Space) ≤ D.Q * Fintype.card D.Box := by
    let bad := univ.filter (fun p : D.Space => (D.T*D.A) p ≠ (D.A^D.q*D.T) p)
    let f (p : D.Space) := ((D.base p.1).val + D.Q - D.N,p.2)
    have inj : Set.InjOn f bad := by
      intro p hp z hz e
      have l := D.detect _ (mem_filter.mp hp).2
      have r := D.detect _ (mem_filter.mp hz).2
      have eq := congrArg Prod.fst e
      change (D.base p.1).val + D.Q - D.N = (D.base z.1).val + D.Q - D.N at eq
      have same : D.base p.1 = D.base z.1 := ZMod.val_injective _ (by omega)
      exact Prod.ext (D.cancel (add_right_cancel same)) (show (f p).2 = (f z).2 from congrArg Prod.snd e)
    have le : bad.card ≤ (range D.Q ×ˢ (univ : Finset D.Box)).card := by
      apply card_le_card_of_injOn f _ inj
      intro p _
      exact mem_product.mpr ⟨mem_range.mpr (by unfold f; dsimp; have := ZMod.val_lt (D.base p.1); have : 2 ≤ D.Q := D.big; omega),mem_univ _⟩
    rw [card_product,card_range,card_univ] at le
    exact le
  have b : 0 < (Fintype.card D.Box : ℝ) := by exact_mod_cast Fintype.card_pos
  have a : 0 < (D.N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne D.N))
  unfold dist Space X
  rw [Fintype.card_prod,ZMod.card,Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) a).mpr
  rw [mul_left_comm,mul_comm _ (D.N:ℝ)]
  have l : (hammingDist (D.T*D.A : Perm D.Space) (D.A^D.q*D.T : Perm D.Space) : ℝ) ≤ D.Q * (Fintype.card D.Box:ℝ) := by exact_mod_cast h
  convert! mul_le_mul_of_nonneg_left l a.le using 1
end Clock
end BSStability
