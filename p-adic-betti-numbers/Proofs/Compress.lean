module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- At the selected character, h averages on either side of P and its powers
commute with each nontrivial residue power of a up to a nontrivial scalar. -/
structure Relations (T : ℕ) (η : K) (h a P : Module.End K V) : Prop where
  hp : ∀ x, h (P x) = P x
  ph : ∀ x, P (h x) = P x
  periodic : ∀ x, (a ^ T) x = η • x
  phase : ∀ i : ℕ, 0 < i → i < T → ∃ (u : ℕ) (c : K), c ≠ 1 ∧
    ∀ x, (h ^ u) ((a ^ i) x) = c • (a ^ i) ((h ^ u) x)

variable {T : ℕ} {η : K} {h a P : Module.End K V}

namespace Relations

theorem hpow (d : Relations T η h a P) {x : V} (hx : P x = x) (u : ℕ) : (h^u) x = x := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simpa only [hx] using d.hp x

theorem phpow (d : Relations T η h a P) (x : V) (u : ℕ) : P ((h^u) x) = P x := by
  induction u with
  | zero => rfl
  | succ u ih => rw [pow_succ', Module.End.mul_apply, d.ph, ih]

theorem vanish (d : Relations T η h a P) {x : V} (hx : P x = x)
    {i : ℕ} (hi : 0 < i) (hi' : i < T) : P ((a ^ i) x) = 0 := by
  obtain ⟨u,c,hc,e⟩ := d.phase i hi hi'
  have eq := d.phpow ((a^i) x) u
  rw [e, d.hpow hx, map_smul] at eq
  have E : (c-1) • P ((a^i) x) = 0 := by rw [sub_smul, one_smul, eq, sub_self]
  exact (smul_eq_zero.mp E).resolve_left (sub_ne_zero.mpr hc)

theorem periodic_pow (d : Relations T η h a P) (k r : ℕ) (x : V) :
    (a ^ (k*T+r)) x = η^k • (a^r) x := by
  rw [pow_add, Module.End.mul_apply, mul_comm, pow_mul]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, d.periodic, ih, pow_succ', mul_smul]

end Relations
end PadicBetti
