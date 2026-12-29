module

public import Proofs.Ordering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Equality of the compressed data forces equality of the integer outputs.
The error from truncating the normalized trace is controlled on the entire
prefix, without assuming that matched slow gates have equal indices. -/
@[expose] public section
namespace ChainLengths.Trace
open Finset
open scoped Classical

variable {B i j a b p v W k N m n : ℕ} {tr tr' : Trace B}

structure Matched (tr tr' : Trace B) (k W : ℕ) : Prop where
  heads : tr.header W = tr'.header W
  slowEq : tr.slow k = tr'.slow k
  midEq : tr.mid k = tr'.mid k
  taxU : unary B (tr.tax k tr.u) = unary B (tr'.tax k tr'.u)
  taxV : unary B (tr.tax k tr.v) = unary B (tr'.tax k tr'.v)
  medium : slots (tr.mid k) (2^k) (tr.offset k) =
    slots (tr'.mid k) (2^k) (tr'.offset k)
  slowL : tr.leftCode k = tr'.leftCode k
  slowR : tr.rightCode W k = tr'.rightCode W k

theorem Matched.symm (h : Matched tr tr' k W) : Matched tr' tr k W :=
  ⟨h.heads.symm,h.slowEq.symm,h.midEq.symm,h.taxU.symm,h.taxV.symm,
   h.medium.symm,h.slowL.symm,h.slowR.symm⟩

theorem Matched.span (h : Matched tr tr' k W) (hk : 64 ≤ k) (hb : B+1 ≤ W)
    (hi : i < B) :
    ∃ a b, a ≤ i ∧ i ≤ b ∧ b < B ∧ tr.u a = tr'.u b ∧
      ((tr.v a = tr'.v b ∧ tr.q a = tr'.q b) ∨ (W ≤ tr.q a ∧ W ≤ tr'.q b)) := by
  by_cases hs : i ∈ tr.slow k
  · have hp : 0 < W := by omega
    obtain ⟨a,b,ha,hl,hr,hu,hp'⟩ := slow_cross hp hb h.slowEq h.slowL h.slowR hs
    exact ⟨a,b,ha,hl,hr,hu,(shared_of_eq hp h.heads).decode hp (by omega) hr hu hp'⟩
  have hm := h.midEq
  have hs' : i ∉ tr'.slow k := by rwa [← h.slowEq]
  have iff : tr.Mid k i ↔ tr'.Mid k i := by
    simpa only [mid,mem_filter,mem_range,hi,true_and] using
      (show i ∈ tr.mid k ↔ i ∈ tr'.mid k by rw [hm])
  have off : tr.Mid k i → tr.offset k i = tr'.offset k i := by
    intro hi'
    have h' := h.medium
    have ht := tr'.offset_lt hk
    rw [← hm] at h' ht
    exact slots_inj (tr.offset_lt hk) ht h' i (mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩)
  have he := ordinary_inj (tr:=tr) (tr':=tr') hk hi
    (fun l => hs (mem_filter.mpr ⟨mem_range.mpr hi,l⟩))
    (fun l => hs' (mem_filter.mpr ⟨mem_range.mpr hi,l⟩)) iff
    (unary_inj h.taxU i hi) (unary_inj h.taxV i hi) off
  exact ⟨i,i,le_rfl,le_rfl,hi,he.1,.inl he.2⟩

noncomputable def err (B W i : ℕ) : ℝ := 2^i*2^B/2^W

theorem err_pos (B W i : ℕ) : 0 < err B W i := by unfold err;positivity

theorem err_double (B W i : ℕ) : err B W (i+1) = err B W i + err B W i := by
  unfold err
  rw [pow_succ]
  ring

theorem Matched.estimate (h : Matched tr tr' k W) (hk : 64 ≤ k) (hb : B+1 ≤ W)
    (hi : i ≤ B) : ∀ l ≤ i, tr'.x l ≤ tr.x l + err B W i := by
  induction i with
  | zero =>
    intro l hl
    rw [Nat.eq_zero_of_le_zero hl,tr.start,tr'.start]
    exact le_add_of_nonneg_right (err_pos _ _ _).le
  | succ i ih =>
    have ih' := ih (by omega)
    have ep := err_pos B W i
    intro l hl
    rw [err_double]
    rcases (Nat.le_succ_iff.mp hl) with lt|rfl
    · exact (ih' l lt).trans (by linarith)
    obtain ⟨a,b,ha,hil,hb',hu,he⟩ := h.span hk hb hi
    have ga := tr.gate a (by omega)
    have gb := tr'.gate b hb'
    refine (tr'.le (Nat.succ_le_succ hil) hb').trans ?_
    refine le_trans ?_ (add_le_add_left (tr.le (Nat.succ_le_succ ha) hi) _)
    rw [ga.sum,gb.sum,← hu,add_add_add_comm]
    refine add_le_add (ih' _ (ga.left.trans ha)) ?_
    rcases he with ⟨hv,hq⟩|⟨_,hq⟩
    · rw [← hv,← hq]
      have h' := div_le_div_of_nonneg_right (ih' _ (ga.right.trans ha))
        (by positivity : 0 ≤ (2:ℝ)^(tr.q a))
      rw [add_div] at h'
      exact h'.trans (add_le_add_right
        (div_le_self ep.le (one_le_pow₀ (by norm_num))) _)
    have hpos := tr.pos (ga.right.trans (ha.trans (by omega)))
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hle := (tr'.bound (gb.right.trans hb'.le)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (gb.right.trans hb'.le))
    unfold err
    exact div_le_div₀ (by positivity) (hle.trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num)))) (by positivity) (pow_le_pow_right₀ (by norm_num) hq)

theorem Matched.near (h : Matched tr tr' k W) (hk : 64 ≤ k) (hb : B+1 ≤ W)
    (hs : B+N+j < W) (hn : Ends tr N j n) (hm : Ends tr' N j m) : m ≤ n := by
  have h' := h.estimate hk hb le_rfl B le_rfl
  have he := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (2:ℝ)^(N+j))
  unfold Ends at hn hm
  rw [add_mul,hn,hm] at he
  have he' : err B W B * 2^(N+j) < 2^B := by
    have e : (2:ℝ)^(B+(N+j)) < 2^W := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at e
    unfold err
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left e (by positivity : 0 < (2:ℝ)^B)]
  have he'' : (m:ℝ) < (n:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2:ℝ)^B)
    rw [add_mul,one_mul]
    exact he.trans_lt (by linarith)
  exact Nat.le_of_lt_succ (by exact_mod_cast he'')

end ChainLengths.Trace
