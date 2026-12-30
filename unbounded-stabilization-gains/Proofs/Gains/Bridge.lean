module

public import Proofs.Gains.Charge
import Mathlib.Tactic.Positivity

/-! Apply the path argument to a shortest chain at any shift. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

namespace Board
variable (b : Board) {h g : ℕ}

lemma minimum (s : b.actors.card ≤ b.s) : b.m + b.actors.card ≤ stableLength b.n := by
  by_contra! p
  have t : stableLength b.n ≤ b.m + (b.actors.card-1) := by omega
  obtain ⟨B,hB,j,l,a,e⟩ := extract b.leading t
  obtain ⟨c⟩ := coding (b:=b) e (by omega) (by omega)
  have := c.lower
  by_cases z : b.actors.card = 0
  · obtain ⟨k,hk⟩ := stable_witness b.n
    have := shift_lower b.leading k
    omega
  omega

lemma restricted (l : length (2^h*b.n) ≤ b.m+h+b.s) :
    ∃ B j, ∃ a : Trace B, Nonempty (Coding b a j) ∧
      length (2^h*b.n) = b.m+h+j ∧ a.t B ≤ length (2^h*b.n) := by
  have hp := lt_of_lt_of_le (by positivity) b.leading
  obtain ⟨w,hw,hi,e⟩ := shortest_increasing (by positivity : 0 < 2^h*b.n)
  let r := length (2^h*b.n)
  have v : Valid w r := ⟨hw,hi⟩
  let B := rank w r
  let j := r-(b.m+h)
  have lo : b.m+h ≤ r := shift_lower b.leading h
  have eq : r = b.m+h+j := by unfold j;omega
  have he : w r = 2^h*b.n := e
  have low : 2^(b.m+h) ≤ w r := by
    rw [he,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ b.leading
  have aux (i : ℕ) : ∃ u v q, i < rank w r → Gate (traceValue w) (clockOf w) i u v q := by
    by_cases h : i < rank w r
    · obtain ⟨u,v,q,hg⟩ := v.gate h
      exact ⟨u,v,q,fun _ => hg⟩
    exact ⟨0,0,0,fun t => (h t).elim⟩
  choose x y q gt using aux
  let a : Trace B := ⟨traceValue w,clockOf w,x,y,q,
    by simp [traceValue,first_zero,relative,tick,rank,hw.1],
    by simp [clockOf,first_zero,tick,rank],fun ha hb => clock_mono hb ha,
    fun _ hi => v.trace_increasing hi,gt⟩
  have ha : a.x B = relative w r := trace_rank w r
  have ed : Ends a b.m j b.n := by
    rw [Ends,ha,relative,div_mul_eq_mul_div,div_eq_iff (by positivity)]
    rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm ((2:ℝ)^h),mul_assoc,
      ←pow_add,mul_assoc,←pow_add,split_time,show h+(b.m+j)=r by omega]
  have time : a.t B ≤ r := by
    exact (clock_lower w r).trans (Nat.sub_le _ _)
  exact ⟨B,j,a,coding ed (by change r ≤ _ at l;omega) (v.few low l),eq,time⟩

lemma charge_bound (s : 4*b.I.card+g ≤ b.s) (m : margin b.s < b.M)
    (l : length (2^h*b.n) ≤ b.m+h+4*b.I.card+g) :
    ∑ i ∈ b.I, (b.P (i,2)+b.P (i,3)) ≤ b.m+h+4*b.I.card+g +
      b.I.card*(2*margin b.s) + (Reps.waste b.R*g+2)*(2*(b.R*b.M)) := by
  obtain ⟨B,j,a,⟨c⟩,eq,t⟩ := b.restricted (h:=h) (by omega)
  exact (c.charge (g:=g) (by omega) m).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (t.trans l) _) _)

end Board
end ChainLengths.Gains
