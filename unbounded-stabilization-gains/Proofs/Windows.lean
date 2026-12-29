module

public import Proofs.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Source distances at steps with a definite growth factor. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {B i j k D l : ℕ} {ρ : ℝ} {S : Finset ℕ} {z : ℕ → ℕ}
namespace Trace
variable (tr : Trace B)

theorem grow (hr : 1 < ρ) (hs : ∀ i ∈ S, ρ*tr.x i ≤ tr.x (i+1))
    (hl : l ≤ j) (hj : j ≤ B) :
    ρ^(S.filter fun i => l ≤ i ∧ i < j).card * tr.x l ≤ tr.x j := by
  induction j,hl using Nat.le_induction with
  | base =>
    have e : (S.filter fun i => l ≤ i ∧ i < l) = ∅ := by ext; simp
    rw [e,card_empty,pow_zero,one_mul]
  | succ j hl ih =>
    have hi := ih (by omega)
    by_cases h : j ∈ S
    · have e : (S.filter fun i => l ≤ i ∧ i < j+1) =
          insert j (S.filter fun i => l ≤ i ∧ i < j) := by
        ext i
        simp only [mem_filter,mem_insert]
        by_cases he : i = j
        · subst i; simp [h,hl]
        rw [show i < j+1 ↔ i < j by omega]; simp [he]
      rw [e,card_insert_of_notMem (by simp),pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left hi (by linarith)).trans (hs _ h)
    have e : (S.filter fun i => l ≤ i ∧ i < j+1) =
        S.filter fun i => l ≤ i ∧ i < j := by
      ext i
      simp only [mem_filter]
      by_cases he : i = j
      · subst i; simp [h]
      rw [show i < j+1 ↔ i < j by omega]
    rw [e]
    exact hi.trans (tr.inc _ hj).le

theorem overlap (hS : S ⊆ range B) (hr : 1 < ρ)
    (hs : ∀ i ∈ S, ρ*tr.x i ≤ tr.x (i+1))
    (hz : ∀ i ∈ S, z i ≤ i ∧ tr.x i < ρ^D * tr.x (z i)) (l : ℕ) :
    (S.filter fun i => z i ≤ l ∧ l < i).card ≤ D := by
  let V := S.filter fun i => z i ≤ l ∧ l < i
  rcases V.eq_empty_or_nonempty with h|h
  · rw [show (S.filter fun i => z i ≤ l ∧ l < i) = ∅ from h]; simp
  let m := V.max' h
  have hm := mem_filter.mp (V.max'_mem h)
  have hmb := mem_range.mp (hS hm.1)
  have hmz := hz m hm.1
  let W := S.filter fun i => z m ≤ i ∧ i < m
  have sub : V ⊆ insert m W := by
    intro i hi
    have le : i ≤ m := le_max' V i hi
    have hl := mem_filter.mp hi
    have hml : z m ≤ l := hm.2.1
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hne =>
      mem_filter.mpr ⟨hl.1,by omega,by omega⟩)
  have gt := (tr.grow hr hs hmz.1 hmb.le).trans_lt hmz.2
  have ha := tr.pos (hmz.1.trans hmb.le)
  have : W.card < D := (pow_lt_pow_iff_right₀ hr).mp (lt_of_mul_lt_mul_right gt ha.le)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans this)

theorem displacements (hS : S ⊆ range B) (hr : 1 < ρ)
    (hs : ∀ i ∈ S, ρ*tr.x i ≤ tr.x (i+1))
    (hz : ∀ i ∈ S, z i ≤ i ∧ tr.x i < ρ^D * tr.x (z i)) :
    ∑ i ∈ S, (i-z i) ≤ B*D := by
  have eq (i : ℕ) (hi : i ∈ S) :
      i-z i = ∑ l ∈ range B, if z i ≤ l ∧ l < i then 1 else 0 := by
    have := mem_range.mp (hS hi)
    have e : ((range B).filter fun l => z i ≤ l ∧ l < i) = Ico (z i) i := by
      ext l; simp;omega
    rw [sum_boole,e,Nat.card_Ico,Nat.cast_id]
  rw [sum_congr rfl eq,sum_comm]
  exact (sum_le_sum (g:=fun _ => D) fun l _ => by
    rw [sum_boole,Nat.cast_id]; exact tr.overlap hS hr hs hz l).trans (by simp)

theorem mid_operands (hk : 0 < k) (hi : i < B) (hm : tr.Mid k i) :
    tr.q i ≤ 8*k ∧ tr.x i < slowRate k^(64*k*k) * tr.x (tr.u i) ∧
    tr.x i < slowRate k^(64*k*k) * tr.x (tr.v i) := by
  have g := tr.gate i hi
  have p := tr.pos hi.le
  have pv := tr.pos (g.right.trans hi.le)
  have hv : tr.x i/(8*k) < tr.x (tr.v i)/2^tr.q i := by
    have h : (1+1/(8*k:ℝ))*tr.x i < tr.x (i+1) := lt_of_not_ge hm.1
    rw [g.sum,add_mul,one_mul,one_div,inv_mul_eq_div] at h
    linarith only [h,tr.le g.left hi.le]
  have low : 8*(k:ℝ) ≤ slowRate k ^ (64*k*k) := by
    have e : ((64*k*k : ℕ):ℝ) * (1/(8*k:ℝ)) = 8*k := by push_cast; field_simp; ring
    exact le_trans (by linarith only [e]) (one_add_mul_le_pow
      (show (-2:ℝ) ≤ 1/(8*k) by exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) (64*k*k))
  have vv : tr.x (tr.v i)/2^tr.q i ≤ tr.x (tr.v i) :=
    div_le_self pv.le (one_le_pow₀ (by norm_num))
  have step (x : ℝ) (hx : tr.x (tr.v i)/2^tr.q i ≤ x) :
      tr.x i < slowRate k^(64*k*k) * x := by
    rw [div_lt_iff₀ (by positivity),mul_comm] at hv
    exact hv.trans_le (mul_le_mul low hx (by positivity) (low.trans' (by positivity)))
  refine ⟨?_,step _ g.larger,step _ vv⟩
  have e := (div_lt_div_iff₀ (by positivity : 0 < (8:ℝ)*k) (by positivity)).mp hv
  have h : (2:ℝ)^tr.q i < 8*k := lt_of_mul_lt_mul_left
    (e.trans_le (mul_le_mul_of_nonneg_right (tr.le g.right hi.le) (by positivity))) p.le
  have h' : (2:ℕ)^tr.q i < 8*k := by exact_mod_cast h
  have := Nat.lt_two_pow_self (n:=tr.q i)
  omega

theorem big_operands (hi : i < B) (hb : tr.Large i) :
    tr.q i = 0 ∧ tr.x i < (7/4:ℝ)^1 * tr.x (tr.u i) ∧
    tr.x i < (7/4:ℝ)^1 * tr.x (tr.v i) := by
  have g := tr.gate i hi
  have p := tr.pos hi.le
  have pv := tr.pos (g.right.trans hi.le)
  have hv : 3/4*tr.x i ≤ tr.x (tr.v i)/2^tr.q i := by
    rw [Large,g.sum] at hb
    linarith only [hb,tr.le g.left hi.le]
  have hq : tr.q i = 0 := by
    by_contra! hne
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ tr.q i by omega)
    have h := (le_div_iff₀ (by positivity)).mp hv
    nlinarith only [h,tr.le g.right hi.le,p,mul_le_mul_of_nonneg_left hu p.le]
  have := g.larger
  rw [hq,pow_zero,div_one] at this hv
  rw [pow_one]
  exact ⟨hq,by linarith,by linarith⟩

end Trace
end ChainLengths
