module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace LampKernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Endpoints of one interval. The central involution c changes the
commutation law of the endpoint involutions a and d according to one bit. -/
structure Ends (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  a : E →ₗ[ℂ] E
  d : E →ₗ[ℂ] E
  c : E →ₗ[ℂ] E
  bit : Bool
  aa : ∀ u, a (a u) = u
  dd : ∀ u, d (d u) = u
  cc : ∀ u, c (c u) = u
  ac : ∀ u, a (c u) = c (a u)
  dc : ∀ u, d (c u) = c (d u)
  twist : ∀ u, d (a (d (a u))) = if bit then u else c u

namespace Ends

variable (b : Ends E)

def B (u : E) := (2 : ℂ)⁻¹ • (b.a u - b.c (b.a u))

def Admits (u : E) : Prop := b.c u = -u ∧ b.a u = b.d u

theorem boundary (u : E) : b.B u = b.d u ↔ b.Admits u := by
  constructor
  · intro h
    have hc : b.c (b.B u) = -b.B u := by
      unfold B
      rw [map_smul, map_sub, b.cc]
      module
    rw [h, ← b.dc, ← map_neg] at hc
    have eq := congrArg b.d hc
    rw [b.dd, b.dd] at eq
    refine ⟨eq, ?_⟩
    rw [← h]
    unfold B
    rw [← b.ac, eq, map_neg]
    module
  · rintro ⟨hc, hd⟩
    unfold B
    rw [← b.ac, hc, map_neg, hd]
    module

theorem vanished (hb : b.bit = false) {u : E} (h : b.Admits u) : u = 0 := by
  have ht := b.twist u
  simp only [hb, Bool.false_eq_true, ite_false, h.2, b.dd, h.1] at ht
  have h2 : (2 : ℂ) • u = 0 := by
    calc
      _ = u + u := by module
      _ = 0 := by nth_rw 1 [ht]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

open scoped ComplexInnerProductSpace

/-- Selector for admissible boundary values. -/
def select (u : E) : E :=
  if b.bit then (4 : ℂ)⁻¹ • ((u + b.d (b.a u)) - b.c (u + b.d (b.a u))) else 0

theorem select_admits (u : E) : b.Admits (b.select u) := by
  unfold select
  split
  next hb =>
    have ht := b.twist u
    simp only [hb, ite_true] at ht
    have hu := congrArg b.d ht
    rw [b.dd] at hu
    constructor
    · rw [map_smul, map_sub, b.cc]
      module
    · simp only [map_smul, map_sub, b.ac, b.dc, map_add, b.dd, hu]
      module
  next => simp [Admits]

theorem inner_select (ha : b.a.IsSymmetric) (hd : b.d.IsSymmetric)
    (hc : b.c.IsSymmetric) {x : E} (h : b.Admits x) (v : E) :
    ⟪b.select v, x⟫ = ⟪v, x⟫ := by
  unfold select
  split
  next =>
    rw [inner_smul_left, RCLike.conj_inv, RCLike.conj_ofNat, inner_sub_left,
      hc, h.1, inner_neg_right, inner_add_left, hd, ← h.2, ha, b.aa]
    ring
  next hb =>
    rw [b.vanished (by simpa using hb) h, inner_zero_right, inner_zero_right]

/-- At step i, the preceding value, including the left boundary condition. -/
def prev (u : ℕ → E) (i : ℕ) := if i = 0 then b.B (u 0) else u (i-1)

/-- The interval has n+1 sites, with both boundary tests active if n=0. -/
def Solves (n : ℕ) (u : ℕ → E) : Prop :=
  (∀ i < n, u (i+1) = b.prev u i) ∧ b.d (u n) = b.prev u n

theorem solve_step {n : ℕ} {u : ℕ → E} (h : b.Solves (n+1) u) : b.Solves n u := by
  refine ⟨fun i hi => h.1 i (by omega), ?_⟩
  have he := h.2
  rw [h.1 n (by omega)] at he
  have hz : b.prev u (n+1) = u n := by simp [prev]
  rw [hz] at he
  exact (congrArg b.d he).symm.trans (b.dd _)

theorem initial {n : ℕ} {u : ℕ → E} (h : b.Solves n u) : b.Admits (u 0) := by
  induction n with
  | zero => exact (b.boundary _).mp (by simpa [prev] using h.2.symm)
  | succ n ih => exact ih (b.solve_step h)

theorem next_eq {n : ℕ} {u : ℕ → E} (h : b.Solves n u) (j : ℕ) (hj : j < n) :
    u (j+1) = b.a (u j) := by
  induction j with
  | zero =>
    have h0 := b.initial h
    rw [h.1 0 hj]
    exact ((b.boundary _).mpr h0).trans h0.2.symm
  | succ j ih =>
    rw [h.1 (j+1) hj, ih (by omega), b.aa]
    simp [prev]

theorem recurrence {n : ℕ} {u : ℕ → E} (h : b.Solves n u) (j : ℕ) (hj : j ≤ n) :
    u j = (b.a ^ j) (u 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [b.next_eq h j hj, ih (by omega), pow_succ', Module.End.mul_apply]

theorem powers_involutive (n : ℕ) (u : E) : (b.a ^ n) ((b.a ^ n) u) = u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ b.a n, Module.End.mul_apply]
    have h : (b.a^n * b.a) u = b.a ((b.a^n) u) := by
      rw [← pow_succ, pow_succ', Module.End.mul_apply]
    rw [h, b.aa, ih]

theorem powers_admit {u : E} (h : b.Admits u) (i : ℕ) :
    b.Admits ((b.a ^ i) u) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    constructor
    · rw [← b.ac, ih.1, map_neg]
    · rw [b.aa, ih.2, b.dd]

theorem converse {u : E} (h : b.Admits u) (n : ℕ) :
    b.Solves n (fun i => (b.a ^ i) u) := by
  have he (j : ℕ) : b.prev (fun i => (b.a ^ i) u) j = b.a ((b.a ^ j) u) := by
    cases j with
    | zero =>
      simp only [prev, ite_true, pow_zero, Module.End.one_apply]
      exact ((b.boundary _).mpr h).trans h.2.symm
    | succ j =>
      simp only [prev, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [pow_succ', Module.End.mul_apply, b.aa]
  constructor
  · intro j _
    simp only [he, pow_succ', Module.End.mul_apply]
  · rw [he, (b.powers_admit h n).2]

end Ends
end LampKernel
