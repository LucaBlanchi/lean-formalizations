module

public import Proofs.Retain
import Mathlib.Tactic.Ring

/-! Only the 2-primary part of the target residue must be fixed in advance.
An idempotent power avoids a separate CRT argument. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter

variable {q L : ℕ} {e r : ℤ}

structure Phase (q L : ℕ) (e : ℤ) : Prop where
  pos : 0 < L
  fixed : e^2 ≡ e [ZMOD (q:ℤ)]
  evaluate : ∀ t, (tower t:ℤ)^L ≡ e [ZMOD (q:ℤ)]
  kill : ∀ᶠ t : ℕ in atTop, (tower t:ℤ)*e ≡ (tower t:ℤ) [ZMOD (q:ℤ)]

lemma phase_exists (hq : 0 < q) : ∃ L e, Phase q L e := by
  let f (i : ℕ) : Fin q := ⟨2^i%q,Nat.mod_lt _ hq⟩
  have hh : ∃ i j : ℕ, i < j ∧ (2:ℕ)^i ≡ 2^j [MOD q] := by
    obtain ⟨i,j,h,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases h.lt_or_gt with l|l
    · exact ⟨i,j,l,congrArg Fin.val eq⟩
    exact ⟨j,i,l,congrArg Fin.val eq.symm⟩
  obtain ⟨i,j,lt,h⟩ := hh
  have step (k : ℕ) (hk : i ≤ k) : 2^k * 2^(j-i) ≡ 2^k [MOD q] := by
    convert h.symm.mul_left (2^(k-i)) using 1 <;> simp only [←pow_add] <;> congr 1 <;> omega
  let L := (j-i)*(i+1)
  have hl : i+1 ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have period (k : ℕ) (hk : i ≤ k) : 2^k * 2^L ≡ 2^k [MOD q] := by
    have it (u : ℕ) : 2^k * 2^((j-i)*u) ≡ 2^k [MOD q] := by
      induction u with
      | zero => simp [Nat.ModEq]
      | succ u ih =>
        rw [Nat.mul_succ,pow_add,← mul_assoc]
        exact (ih.mul_right _).trans (step _ hk)
    exact it _
  have id : (2:ℤ)^L * (2:ℤ)^L ≡ (2:ℤ)^L [ZMOD (q:ℤ)] := by
    simpa using Int.natCast_modEq_iff.mpr (period L (by omega))
  refine ⟨L,2^L,by omega,by rw [sq]; exact id,?_,?_⟩
  · intro t
    induction t with
    | zero => simp [tower]
    | succ t ih =>
      rw [tower_add,pow_one,Nat.cast_pow,←pow_mul,mul_comm 2,pow_mul,sq]
      exact (ih.mul ih).trans id
  filter_upwards [eventually_ge_atTop i] with t ht
  simpa [tower] using Int.natCast_modEq_iff.mpr (period (2^t) (ht.trans Nat.lt_two_pow_self.le))

def Anchor (q : ℕ) (r e x : ℤ) := x*(1-e) ≡ r*(1-e) [ZMOD (q:ℤ)]

lemma Phase.keep (h : Phase q L e) {P : ℤ[X]} (res : Anchor q r e (P.coeff 0)) :
    ∀ᶠ t : ℕ in atTop, Anchor q r e (P.eval (tower t:ℤ)) := by
  filter_upwards [h.kill] with t ht
  have step : (tower t:ℤ) * (1-e) ≡ 0 [ZMOD (q:ℤ)] := by
    rw [mul_sub,mul_one]
    simpa using (Int.ModEq.refl (tower t:ℤ)).sub ht
  unfold Anchor
  conv_lhs => rw [← X_mul_divX_add P]
  rw [eval_add,eval_mul,eval_C,eval_X,add_mul,mul_right_comm]
  simpa using (step.mul_right (P.divX.eval (tower t:ℤ))).add res

lemma Phase.land (h : Phase q L e) {x v : ℤ} (res : Anchor q r e x)
    (modulo : x+v+1 ≡ r [ZMOD (q:ℤ)]) (t : ℕ) :
    value x v L 1 t ≡ r [ZMOD (q:ℤ)] := by
  simp only [value,climb,eval_mul,eval_add,eval_C,eval_pow,eval_X,mul_one]
  have E := h.evaluate t
  refine (((E.mul_left v).add_left x).add ((E.pow 2).trans h.fixed)).trans ?_
  convert res.add (modulo.mul_right e) using 1 <;> ring

end PolyPowers
