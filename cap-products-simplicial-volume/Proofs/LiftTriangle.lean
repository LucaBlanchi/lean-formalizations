module

public import Proofs.LiftPhase

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Lift

def sign (s : Lift n m) (i j k : Fin (m+1)) : ℂ :=
  (s.edge i j).phase * (s.edge j k).phase / (s.edge i k).phase

theorem sign_sq (s : Lift n m) (i j k : Fin (m+1)) : (s.sign i j k)^2 = 1 := by
  rw [sign, div_pow, mul_pow, edge_phase_sq, edge_phase_sq, edge_phase_sq]
  have hi := s.coord_ne (StdSimplex.single i)
  have hj := s.coord_ne (StdSimplex.single j)
  have hk := s.coord_ne (StdSimplex.single k)
  field_simp

theorem sign_congr {s w : Lift n m} (h : s.down = w.down) (i j k : Fin (m+1)) :
    s.sign i j k = w.sign i j k := by
  obtain ⟨r, hr, hn, he⟩ := sqrt_ratio h
  have hc := edge_change s w r hr hn he
  unfold sign
  rw [hc, hc, hc]
  have hi := hn (StdSimplex.single i)
  have hj := hn (StdSimplex.single j)
  have hk := hn (StdSimplex.single k)
  have hp := (w.edge i k).phase_ne
  field_simp

theorem edge_restrict (s : Lift n m) (f : Fin (k+1) → Fin (m+1)) (i j : Fin (k+1)) :
    (s.restrict f).edge i j = s.edge (f i) (f j) := by
  rw [edge, restrict_restrict, edge]
  congr 1
  funext t
  dsimp only [Function.comp]
  split <;> rfl

theorem sign_restrict (s : Lift n m) (f : Fin (k+1) → Fin (m+1)) (i j l : Fin (k+1)) :
    (s.restrict f).sign i j l = s.sign (f i) (f j) (f l) := by
  simp only [sign, edge_restrict]

def bit (z : ℂ) : ZMod 2 := if z = 1 then 0 else 1

theorem bit_mul {z w : ℂ} (hz : z^2=1) (hw : w^2=1) :
    bit (z*w) = bit z + bit w := by
  rw [← one_pow (M := ℂ) 2, sq_eq_sq_iff_eq_or_eq_neg] at hz hw
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num [bit]; decide

theorem four (s : Lift n m) (i j k l : Fin (m+1)) :
    bit (s.sign j k l) + bit (s.sign i k l) + bit (s.sign i j l) + bit (s.sign i j k) = 0 := by
  have he : s.sign j k l * s.sign i j l = s.sign i k l * s.sign i j k := by
    have h₁ := (s.edge j l).phase_ne
    have h₂ := (s.edge i l).phase_ne
    have h₃ := (s.edge i k).phase_ne
    unfold sign
    field_simp
  have hb := congrArg bit he
  rw [bit_mul (sign_sq _ _ _ _) (sign_sq _ _ _ _),
      bit_mul (sign_sq _ _ _ _) (sign_sq _ _ _ _)] at hb
  rw [add_right_comm (bit (s.sign j k l)), hb, add_assoc]
  clear hb
  generalize bit (s.sign i k l) = a
  generalize bit (s.sign i j k) = b
  revert a b
  decide

def chern (n : ℕ) (x : singular n _⦋2⦌) : ZMod 2 := bit ((pick x).sign 0 1 2)

theorem chern_down (s : Lift n 2) : chern n s.down = bit (s.sign 0 1 2) :=
  congrArg bit (sign_congr (pick_down s.down) _ _ _)

theorem chern_closed (n : ℕ) : Closed (ZMod 2) (chern n) := by
  intro x
  obtain ⟨s,rfl⟩ := surj x
  have h1 : (-1 : ZMod 2) = 1 := by decide
  simp only [h1,one_pow,one_smul, sum_range_succ, sum_range_zero, zero_add,
    face, restrict_down, chern_down, sign_restrict]
  exact s.four 0 1 2 3

def generator (n : ℕ) : cocycles (ZMod 2) (singular n) 2 := ⟨chern n, chern_closed n⟩

end Lift

end
end CapVolume.Projective
