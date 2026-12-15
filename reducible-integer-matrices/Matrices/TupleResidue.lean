module

public import Matrices.FrobeniusDensity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic

@[expose] public section


namespace Matrices
open Matrix
noncomputable section

variable {I : Type*}

abbrev TupleCoord (k : I → ℕ) := Σ i, Fin (k i) × Fin (k i)

def tupleEquiv (k : I → ℕ) (R : Type*) :
    (∀ i, Matrix (Fin (k i)) (Fin (k i)) R) ≃ Matrix (TupleCoord k) Unit R where
  toFun A := Matrix.of fun z _ => A z.1 z.2.1 z.2.2
  invFun x i := Matrix.of fun j l => x ⟨i,j,l⟩ ()
  left_inv _ := rfl
  right_inv x := by ext z j; cases j; rfl

variable [Fintype I] {k : I → ℕ}

def tupleDenom (k : I → ℕ) : ℕ := 2 ^ (Fintype.card I + 1) * ∏ i, k i ^ k i

theorem tupleDenom_pos (k : I → ℕ) : 0 < tupleDenom k := by
  refine Nat.mul_pos (by positivity) (Finset.prod_pos fun i _ => ?_)
  cases k i with
  | zero => simp
  | succ n => positivity

def tupleDelta (k : I → ℕ) : ℝ := 1 - 1 / (tupleDenom k : ℝ)

theorem tupleDelta_lt_one (k : I → ℕ) : tupleDelta k < 1 :=
  sub_lt_self _ (one_div_pos.mpr (by exact_mod_cast tupleDenom_pos k))

theorem tupleDelta_nonneg (k : I → ℕ) : 0 ≤ tupleDelta k := by
  have h : (1:ℝ) ≤ tupleDenom k := by exact_mod_cast tupleDenom_pos k
  exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h |>.trans_eq (one_div_one))

def tupleBad (σ : ∀ i, Equiv.Perm (Fin (k i))) (p : ℕ) [Fact p.Prime] :
    Finset (Matrix (TupleCoord k) Unit (ZMod p)) := by
  classical
  exact Finset.univ.filter fun A => ¬ FrobeniusTuple σ ((tupleEquiv k (ZMod p)).symm A)

theorem mem_tupleBad_iff (σ : ∀ i, Equiv.Perm (Fin (k i))) {p : ℕ} [Fact p.Prime]
    (A : Matrix (TupleCoord k) Unit (ZMod p)) :
    A ∈ tupleBad σ p ↔ ¬ FrobeniusTuple σ ((tupleEquiv k (ZMod p)).symm A) := by
  classical
  simp [tupleBad]

theorem tupleBad_density (σ : ∀ i, Equiv.Perm (Fin (k i))) {p : ℕ} [Fact p.Prime]
    (hp : 2 * (∑ i, k i) ^ 2 ≤ p) :
    ((tupleBad σ p).card : ℝ) / (p:ℝ) ^ (Fintype.card (TupleCoord k) * Fintype.card Unit)
      ≤ tupleDelta k := by
  classical
  let E := tupleEquiv k (ZMod p)
  let G := {A : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod p) // FrobeniusTuple σ A}
  let N := ∑ i, k i ^ 2
  have hn : Fintype.card (TupleCoord k) * Fintype.card Unit = N := by
    simp [TupleCoord,N,pow_two]
  have hc : Nat.card G + (tupleBad σ p).card ≤ p ^ N := by
    let f : G ⊕ ↥(tupleBad σ p) → Matrix (TupleCoord k) Unit (ZMod p) :=
      Sum.elim (fun x => E x.val) (fun y => y.val)
    have hne (x : G) (y : ↥(tupleBad σ p)) : E x.val ≠ y.val := by
      intro h
      have hy := (mem_tupleBad_iff σ y.val).mp y.property
      rw [← h] at hy
      exact hy (by simpa [E] using x.property)
    have hi : Function.Injective f := by
      rintro (x|x) (y|y) h
      · exact congrArg Sum.inl (Subtype.ext (E.injective h))
      · exact (hne x y h).elim
      · exact (hne y x h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    have hh := Nat.card_le_card_of_injective f hi
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := ↥(tupleBad σ p)), Fintype.card_coe] at hh
    refine hh.trans_eq ?_
    change Nat.card (TupleCoord k → Unit → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, ← pow_mul, mul_comm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hn]
  have h1 : (Nat.card G : ℝ) + (tupleBad σ p).card ≤ (p:ℝ)^N := by exact_mod_cast hc
  have h2 : (p:ℝ)^N ≤ (tupleDenom k : ℝ) * Nat.card G := by
    exact_mod_cast frobenius_density σ hp
  have hd : (0:ℝ) < tupleDenom k := by exact_mod_cast tupleDenom_pos k
  have hq : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [hn, div_le_iff₀ (pow_pos hq N), tupleDelta, sub_mul, one_mul, one_div, inv_mul_eq_div]
  linarith only [h1,(div_le_iff₀ hd).mpr (h2.trans_eq (mul_comm _ _))]

end
end Matrices

