module

public import Proofs.Lift

@[expose] public noncomputable section

namespace LampKernel.System

open scoped ComplexInnerProductSpace
open Classical

variable {G : Type} [Group G] (s : System G)
variable {n m i j : ℕ} {u v : Space G}

def q (n : ℕ) (u : Space G) := (s.ends n).select (s.p n u)

theorem q_admits (n : ℕ) (u : Space G) : (s.ends n).Admits (s.q n u) :=
  (s.ends n).select_admits _

theorem q_matches (n : ℕ) (u : Space G) : s.Matches (pattern n) (s.q n u) := by
  have he : s.p n (s.p n u) = s.p n u := s.proj_fixed (s.proj_matches _ _)
  have e : s.p n (s.q n u) = s.q n u := by
    let x := s.p n u + s.A (n+2) (s.A 0 (s.p n u))
    have hx : s.p n x = x := by unfold x; rw [map_add, s.pA, s.pA, he]
    change s.p n (if s.bit n then (4 : ℂ)⁻¹ • (x - s.C x) else 0) =
      (if s.bit n then (4 : ℂ)⁻¹ • (x - s.C x) else 0)
    split
    · rw [map_smul, map_sub, s.pC, hx]
    · exact map_zero _
  rw [← e]
  exact s.proj_matches _ _

theorem q_inner (hv : s.Matches (pattern n) v) (ha : (s.ends n).Admits v) (x : Space G) :
    ⟪s.q n x,v⟫ = ⟪x,v⟫ := by
  rw [q, (s.ends n).inner_select (reg_symm (s.aa _)) (reg_symm (s.aa _))
    (reg_symm s.cc) ha]
  exact s.proj_inner hv _

def pt (i : ℕ) := s.a 0 ^ i * s.t i

theorem time_pt (i : ℕ) : s.time (s.pt i) = i := by
  have hh (j : ℕ) (g : G) : s.time (s.a 0 ^ j * g) = s.time g := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, s.time_a, ih]
  rw [pt, hh, ← mul_one (s.t i), s.time_t, s.time_one, add_zero]

theorem q_delta_formula (n : ℕ) (g h : G) : s.q n (delta g) h =
    if s.bit n then (4 : ℂ)⁻¹ *
      ((s.p n (delta g) h + s.p n (delta (s.a (n+2) * (s.a 0 * g))) h) -
       (s.p n (delta (s.c * g)) h + s.p n (delta (s.c * (s.a (n+2) * (s.a 0 * g)))) h))
    else 0 := by
  have eA (i : ℤ) (g : G) : reg (s.a i) (s.p n (delta g)) = s.p n (delta (s.a i * g)) := by
    rw [← reg_delta]; exact (s.pA n i _).symm
  have eC (g : G) : reg s.c (s.p n (delta g)) = s.p n (delta (s.c * g)) := by
    rw [← reg_delta]; exact (s.pC n _).symm
  simp only [q, Ends.select, ends, map_add, eA, eC]
  cases s.bit n <;> rfl

def contribution (n : ℕ) : ℂ := if s.bit n then (4 : ℂ)⁻¹ * weight n else 0

theorem q_diagonal (n : ℕ) (g : G) : s.q n (delta g) g = s.contribution n := by
  have hz (y : G) (h : s.strip y ≠ s.strip g) : s.p n (delta y) g = 0 :=
    s.proj_zero s.strip (fun i _ _ => s.strip_l i) h
  have hd : s.p n (delta g) g = weight n := by
    rw [p, s.proj_diagonal (pattern_distinct n)]
    simp [weight, pattern]
  rw [s.q_delta_formula, hz _ (s.strip_c _), hz _ (s.strip_u _ _),
    hz _ (s.strip_cu _ _), hd, add_zero, add_zero, sub_zero]
  rfl

theorem q_offdiag (n : ℕ) (hne : i ≠ j) : s.q n (delta (s.pt i)) (s.pt j) = 0 := by
  have hz (y : G) (h : s.time y = i) : s.p n (delta y) (s.pt j) = 0 :=
    s.proj_zero s.time (fun k _ _ => s.time_l k) (by rw [h, s.time_pt]; omega)
  rw [s.q_delta_formula, hz _ (s.time_pt i), hz _ (by rw [s.time_a, s.time_a, s.time_pt]),
    hz _ (by rw [s.time_c, s.time_pt]), hz _ (by rw [s.time_c, s.time_a, s.time_a, s.time_pt])]
  simp

end LampKernel.System
