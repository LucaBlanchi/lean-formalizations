module

public import Proofs.Decode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A code with at most (C N)^s possible values, uniformly in the shift. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {B i j a b p v W k N m n s : ℕ}

theorem join_bits (h : i < 2^a) (h' : j < 2^b) :
    joinCode (2^a) i j < 2^(a+b) := by rw [pow_add]; exact join_lt h h'

namespace Trace
variable (tr : Trace B)

noncomputable def bulk (W k : ℕ) :=
  joinCode (2^(k*(tr.mid k).card)) (slots (tr.mid k) (2^k) (tr.offset k)) (tr.rightCode W k)

theorem medium_lt (hk : 64 ≤ k) :
    slots (tr.mid k) (2^k) (tr.offset k) < 2^(k*(tr.mid k).card) := by
  rw [pow_mul]
  exact slots_lt (tr.offset_lt hk)

theorem bulk_lt (hk : 64 ≤ k) (hb : B+1 ≤ W) (hw : 16*W ≤ 2^(8*k+16))
    (hl : (2:ℝ)^B ≤ tr.x B * 2^s) : tr.bulk W k < 2^(8*k*s+18*B) := by
  have ht := tr.cost_bound (k:=k) (by omega) hl
  have h : (tr.slow k).card ≤ B := by
    simpa only [card_range] using card_le_card (show tr.slow k ⊆ range B from filter_subset _ _)
  have he : tr.rightCode W k < 2^((8*k+16)*(tr.slow k).card) := by
    rw [pow_mul]
    exact (tr.right_lt (by omega) hb k).trans_le (Nat.pow_le_pow_left hw _)
  refine (join_bits (tr.medium_lt hk) he).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  rw [add_mul]
  omega

noncomputable def pack (W k : ℕ) :=
  joinCode (2^B) (setCode B (tr.slow k)) <|
  joinCode (2^B) (setCode B (tr.mid k)) <|
  joinCode (2^(7*B+6)) (tr.header W) <|
  joinCode (2^(B+B+(B+1))) (unary B (tr.tax k tr.u)) <|
  joinCode (2^(B+B+(B+1))) (unary B (tr.tax k tr.v)) <|
  joinCode (2^(B+B)) (tr.leftCode k) (tr.bulk W k)

theorem pack_lt (hk : 64 ≤ k) (hb : B+1 ≤ W) (hw : 16*W ≤ 2^(8*k+16))
    (hl : (2:ℝ)^B ≤ tr.x B * 2^s) :
    tr.pack W k < 2^(8*k*s+35*B+8) := by
  have hp : 0 < k := by omega
  have h := join_bits (set_lt (show tr.slow k ⊆ range B from filter_subset _ _))
    (join_bits (set_lt (show tr.mid k ⊆ range B from filter_subset _ _))
    (join_bits (tr.header_lt (W:=W) (by omega))
    (join_bits (unary_lt (tr.tax_le hp (.inl rfl)))
    (join_bits (unary_lt (tr.tax_le hp (.inr rfl)))
    (join_bits (tr.left_lt k) (tr.bulk_lt hk hb hw hl))))))
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

variable {tr} {tr' : Trace B}

theorem pack_inj (hk : 64 ≤ k) (hb : B+1 ≤ W) (he : tr.pack W k = tr'.pack W k) :
    Matched tr tr' k W := by
  have hp : 0 < k := by omega
  have hw : 0 < W := by omega
  have hs (t : Trace B) : t.slow k ⊆ range B := filter_subset _ _
  have hm (t : Trace B) : t.mid k ⊆ range B := filter_subset _ _
  obtain ⟨es,e⟩ := split_code (set_lt (hs tr)) (set_lt (hs tr')) he
  obtain ⟨em,e⟩ := split_code (set_lt (hm tr)) (set_lt (hm tr')) e
  obtain ⟨eh,e⟩ := split_code (tr.header_lt hw) (tr'.header_lt hw) e
  obtain ⟨eu,e⟩ := split_code (unary_lt (tr.tax_le hp (.inl rfl)))
    (unary_lt (tr'.tax_le hp (.inl rfl))) e
  obtain ⟨ev,e⟩ := split_code (unary_lt (tr.tax_le hp (.inr rfl)))
    (unary_lt (tr'.tax_le hp (.inr rfl))) e
  obtain ⟨el,e⟩ := split_code (tr.left_lt k) (tr'.left_lt k) e
  have eq := set_inj (hm tr) (hm tr') em
  have c := congrArg Finset.card eq
  have ht := tr'.medium_lt hk
  unfold bulk at e
  rw [← c] at ht e
  obtain ⟨e₁,e₂⟩ := split_code (tr.medium_lt hk) ht e
  exact ⟨eh,set_inj (hs tr) (hs tr') es,eq,eu,ev,e₁,el,e₂⟩

noncomputable def code (tr : Trace B) (N s k j : ℕ) :=
  joinCode (6*s+1) B (joinCode (s+1) j (tr.pack (16*N) k))

theorem code_lt (hk : 64 ≤ k) (hs : 1 ≤ s) (hN : s ≤ N) (hn : 2^N ≤ n)
    (hu : 2^(8*k) ≤ N) (hv : N < 2^(8*k+8)) (hb : B ≤ 6*s) (hj : j ≤ s)
    (he : Ends tr N j n) : tr.code N s k j < (2^225*N)^s := by
  have hw : 16*(16*N) ≤ 2^(8*k+16) := by
    rw [show 8*k+16 = 8*k+8+8 by omega,pow_add _ _ 8]
    linarith only [hv]
  have h := join_lt (show B < 6*s+1 by omega)
    (join_lt (show j < s+1 by omega) (tr.pack_lt hk (by omega) hw (tr.budget he hn hj)))
  refine h.trans_le ?_
  calc
    _ ≤ 2^(6*s)*(2^s*2^(8*k*s+35*B+8)) :=
      Nat.mul_le_mul Nat.lt_two_pow_self (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
    _ ≤ 2^(225*s+8*k*s) := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by
      rw [pow_add,pow_mul,pow_mul,mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)

theorem code_inj {B' j' : ℕ} {t : Trace B'} (hk : 64 ≤ k) (hs : 1 ≤ s) (hN : s ≤ N)
    (hb : B ≤ 6*s) (hj : j ≤ s) (hn : Ends tr N j n)
    (hb' : B' ≤ 6*s) (hj' : j' ≤ s) (hm : Ends t N j' m)
    (he : tr.code N s k j = t.code N s k j') : n = m := by
  obtain ⟨e,e'⟩ := split_code (show B < 6*s+1 by omega) (show B' < 6*s+1 by omega) he
  subst B'
  obtain ⟨e,e''⟩ := split_code (show j < s+1 by omega) (show j' < s+1 by omega) e'
  subst j'
  have h := pack_inj hk (by omega) e''
  exact le_antisymm (h.symm.near hk (by omega) (by omega) hm hn)
    (h.near hk (by omega) (by omega) hn hm)

end Trace
end ChainLengths
