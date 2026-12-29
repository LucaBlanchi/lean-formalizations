module

public import Proofs.Cuts

@[expose] public noncomputable section

namespace LampKernel

open scoped ComplexInnerProductSpace
open Classical

variable {G : Type} [Group G]

/-- Relations needed for the computation, with interval length n+1.
The time and strip functions distinguish terms of the regular trace. -/
structure System (G : Type) [Group G] extends Lamps G where
  a : ℤ → G
  t : ℤ → G
  c : G
  bit : ℕ → Bool
  t_zero : t 0 = 1
  t_add : ∀ i j, t (i+j) = t i * t j
  tl : ∀ i j, t i * l j = l (i+j) * t i
  ta : ∀ i j, t i * a j = a (i+j) * t i
  ac : ∀ i, a i * c = c * a i
  la : ∀ i j, l i * a j = a j * l i
  lc : ∀ i, l i * c = c * l i
  aa : ∀ i, a i * a i = 1
  cc : c * c = 1
  twist : ∀ n : ℕ, (a (n+2) * a 0) * (a (n+2) * a 0) = if bit n then 1 else c
  time : G → ℤ
  time_one : time 1 = 0
  time_t : ∀ i g, time (t i * g) = i + time g
  time_a : ∀ i g, time (a i * g) = time g
  time_l : ∀ i g, time (l i * g) = time g
  time_c : ∀ g, time (c * g) = time g
  strip : G → G
  strip_l : ∀ i g, strip (l i * g) = strip g
  strip_c : ∀ g, strip (c * g) ≠ strip g
  strip_u : ∀ (n : ℕ) g, strip (a (n+2) * (a 0 * g)) ≠ strip g
  strip_cu : ∀ (n : ℕ) g, strip (c * (a (n+2) * (a 0 * g))) ≠ strip g

namespace System

variable (s : System G)

def ends (n : ℕ) : Ends (Space G) where
  a := reg (s.a 0)
  c := reg s.c
  d := reg (s.a (n+2))
  bit := s.bit n
  aa := reg_inv (s.aa _)
  dd := reg_inv (s.aa _)
  cc := reg_inv s.cc
  ac := reg_comm (s.ac _)
  dc := reg_comm (s.ac _)
  twist u := by
    rw [← reg_mul (s.a _) (s.a 0), ← reg_mul (s.a _) (s.a 0),
      ← reg_mul, s.twist n]
    split <;> simp

def T (i : ℤ) := reg (s.t i)
def A (i : ℤ) := reg (s.a i)
def L (i : ℤ) := reg (s.l i)
def C := reg s.c
def P (i : ℤ) : Space G →ₗ[ℂ] Space G := (2 : ℂ)⁻¹ • (1 + s.L i)
def Q (i : ℤ) : Space G →ₗ[ℂ] Space G := (2 : ℂ)⁻¹ • (1 - s.L i)
def B : Space G →ₗ[ℂ] Space G := (2 : ℂ)⁻¹ • (s.A 0 - s.C * s.A 0)

/-- The operator before clearing the denominator four. -/
def op : Space G →ₗ[ℂ] Space G :=
  s.P 0 * s.T 1 - s.T (-1) * s.P 0 - s.Q (-1) * s.B + s.Q 0 * s.A 2

def p (n : ℕ) := s.proj (pattern n)

theorem T_zero (u : Space G) : s.T 0 u = u := by simp [T, s.t_zero]

theorem T_add (i j : ℤ) (u : Space G) : s.T i (s.T j u) = s.T (i+j) u := by
  rw [T, T, T, ← reg_mul, s.t_add]

theorem T_neg (i : ℤ) : (s.t i)⁻¹ = s.t (-i) := by
  apply inv_eq_of_mul_eq_one_left
  rw [← s.t_add, neg_add_cancel, s.t_zero]

theorem T_adj (i : ℤ) (u v : Space G) : ⟪s.T i u, v⟫ = ⟪u, s.T (-i) v⟫ := by
  rw [T, reg_adj, s.T_neg]; rfl

theorem TL (i j : ℤ) (u : Space G) : s.T i (s.L j u) = s.L (i+j) (s.T i u) := by
  unfold T L
  rw [← reg_mul, s.tl, reg_mul]

theorem TA (i j : ℤ) (u : Space G) : s.T i (s.A j u) = s.A (i+j) (s.T i u) := by
  unfold T A
  rw [← reg_mul, s.ta, reg_mul]

theorem LP (i : ℤ) (u : Space G) : s.P i u = (2 : ℂ)⁻¹ • (u + s.L i u) := rfl
theorem LQ (i : ℤ) (u : Space G) : s.Q i u = (2 : ℂ)⁻¹ • (u - s.L i u) := rfl

theorem TP (i j : ℤ) (u : Space G) : s.T i (s.P j u) = s.P (i+j) (s.T i u) := by
  rw [s.LP, s.LP, map_smul, map_add, s.TL]

theorem TQ (i j : ℤ) (u : Space G) : s.T i (s.Q j u) = s.Q (i+j) (s.T i u) := by
  rw [s.LQ, s.LQ, map_smul, map_sub, s.TL]

theorem pA (n : ℕ) (i : ℤ) (u : Space G) : s.p n (s.A i u) = s.A i (s.p n u) :=
  s.proj_reg (fun j => s.la j i) _

theorem pC (n : ℕ) (u : Space G) : s.p n (s.C u) = s.C (s.p n u) :=
  s.proj_reg s.lc _

theorem pB (n : ℕ) (u : Space G) : s.p n (s.B u) = s.B (s.p n u) := by
  simp only [B, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    map_smul, map_sub, s.pC, s.pA]

theorem pattern_test {n : ℕ} {i : ℤ} {b : Bool} (h : (i,b) ∈ pattern n) (u : Space G) :
    s.p n (s.P i u) = (if b then s.p n u else 0) ∧
    s.p n (s.Q i u) = (if b then 0 else s.p n u) := by
  have hh : s.p n (s.L i u) = sign b • s.p n u := s.proj_lamp h u
  rw [s.LP, s.LQ, map_smul, map_smul, map_add, map_sub, hh]
  cases b <;> constructor <;> simp [sign] <;> module

theorem pattern_right {n : ℕ} {j : ℕ} (hj : j ≤ n) :
    ((j : ℤ),decide (j < n)) ∈ pattern n := by
  rw [mem_pattern]
  by_cases h : j < n
  · exact Or.inr <| Or.inr ⟨by omega,by omega,decide_eq_true h⟩
  · exact Or.inr <| Or.inl ⟨by omega,decide_eq_false h⟩

theorem pattern_left {n : ℕ} {j : ℕ} (hj : j ≤ n) :
    ((j : ℤ) + -1,decide (j ≠ 0)) ∈ pattern n := by
  rw [mem_pattern]
  by_cases h : j ≠ 0
  · exact Or.inr <| Or.inr ⟨by omega,by omega,decide_eq_true h⟩
  · exact Or.inl ⟨by omega,decide_eq_false h⟩

/-- Coordinates obtained by translating to the left endpoint. -/
def slice (n : ℕ) (v : Space G) (j : ℕ) := s.p n (s.T j v)

theorem projected_equation (n : ℕ) (v : Space G) (j : ℕ) (hj : j ≤ n) :
    s.slice n (s.op v) j =
      (if j < n then s.slice n v (j+1) else 0) -
      (s.ends n).prev (s.slice n v) j +
      (if j < n then 0 else s.A (j+2) (s.slice n v j)) := by
  have hr := s.pattern_test (pattern_right hj)
  have hl := s.pattern_test (pattern_left hj)
  simp only [op, slice, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
    map_add, map_sub, s.TP, s.TQ, s.T_add, add_zero, (hr _).1, (hl _).1,
    (hr _).2, (hl _).2, s.TA, s.pA, Nat.cast_add, Nat.cast_one, Ends.prev]
  by_cases hj0 : j = 0
  · subst j
    have e : (s.ends n).B = ⇑s.B := rfl
    simp [s.T_zero, s.pB, e]
  · have eq : (j : ℤ) + -1 = ((j-1 : ℕ) : ℤ) := by omega
    simp [hj0,eq]

theorem from_kernel {v : Space G} (h : s.op v = 0) (n : ℕ) :
    (s.ends n).Solves n (s.slice n v) := by
  constructor
  · intro j hj
    have eq := s.projected_equation n v j hj.le
    rw [h, ite_eq_left hj, ite_eq_left hj, add_zero] at eq
    exact sub_eq_zero.mp (eq.symm.trans (by simp [slice]))
  · have eq := s.projected_equation n v n le_rfl
    rw [h, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), zero_sub, neg_add_eq_sub] at eq
    exact sub_eq_zero.mp (eq.symm.trans (by simp [slice]))

end System
end LampKernel
