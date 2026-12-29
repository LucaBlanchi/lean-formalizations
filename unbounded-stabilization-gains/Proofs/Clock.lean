module

public import Proofs.Address
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Clock gaps may be enormous. Clip each gap at W, then give denser
buckets a finer mesh, keeping the total number of cells linear. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {B i j k W : ℕ}

noncomputable def Near (i j : ℕ) := i ≤ j+1 ∧ j ≤ i+1

noncomputable def crowd (b : ℕ → ℕ) (B j : ℕ) := (range (B+1)).filter (Near j ∘ b)

noncomputable def weight (b : ℕ → ℕ) (B j : ℕ) := (crowd b B j).card + 1

theorem weight_sum (b : ℕ → ℕ) (B : ℕ) :
    ∑ j ∈ range (B+1), weight b B j ≤ 4*(B+1) := by
  have aux (i : ℕ) : ((range (B+1)).filter (fun j => Near j (b i))).card ≤ 3 := by
    refine le_trans (card_le_card (t:={b i-1,b i,b i+1}) ?_) ?_
    · intro j hj
      have ⟨hl,hr⟩ := (mem_filter.mp hj).2
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (by simp)))
  simp only [weight,crowd,sum_add_distrib,Function.comp_apply,card_filter]
  rw [sum_comm]
  simp only [← card_filter]
  have h := sum_le_sum (s:=range (B+1)) (fun i _ => aux i)
  simpa only [sum_const,card_range,smul_eq_mul,mul_one] using
    (show (∑ i ∈ range (B+1), ((range (B+1)).filter (fun j => Near j (b i))).card)
      + ∑ _i ∈ range (B+1), 1 ≤ 4*(B+1) by
        simp only [sum_const,card_range,smul_eq_mul,mul_one] at h ⊢
        omega)

namespace Trace
variable (tr : Trace B)

noncomputable def z (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => z W i + min W (tr.t (i+1)-tr.t i)

theorem z_mono (W : ℕ) : Monotone (tr.z W) :=
  monotone_nat_of_le_succ (by intro i;rw [z];omega)

theorem z_le (W i : ℕ) : tr.z W i ≤ W*i := by
  induction i with
  | zero => simp [z]
  | succ i ih => rw [z,mul_add,mul_one];omega

theorem z_clip (W : ℕ) (hi : i ≤ j) (hj : j ≤ B) :
    min W (tr.z W j - tr.z W i) = min W (tr.t j - tr.t i) := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have h1 := ih (by omega)
    have h2 := tr.mono h (by omega)
    have h3 := tr.mono (Nat.le_succ j) hj
    have h4 := tr.z_mono W h
    change min W (tr.z W (j+1) - tr.z W i) = min W (tr.t (j+1) - tr.t i)
    rw [z]
    simp only [Nat.succ_eq_add_one] at h3 ⊢
    omega

theorem z_gate (hi : i < B) (hq : tr.q i < W) :
    tr.z W (tr.v i) + tr.q i ≤ tr.z W (tr.u i + 1) ∧
    tr.z W (tr.u i + 1) ≤ tr.z W (tr.v i + 1) + tr.q i := by
  have g := tr.gate i hi
  have huv := g.left
  have hv := g.right
  have hlo := g.lo
  have hhi := g.hi
  have := tr.z_clip W (show tr.v i ≤ i+1 by omega) (by omega)
  have := tr.z_clip W (show tr.v i + 1 ≤ i+1 by omega) (by omega)
  have := tr.z_clip W (show tr.u i + 1 ≤ i+1 by omega) (by omega)
  have := tr.z_mono W (show tr.u i + 1 ≤ i+1 by omega)
  have := tr.z_mono W (show tr.v i ≤ i+1 by omega)
  have := g.same
  omega

noncomputable def bucket (W i : ℕ) := tr.z W i / W
noncomputable def w (W : ℕ) := weight (tr.bucket W) B
noncomputable def cell (W i : ℕ) := (tr.z W i % W * tr.w W (tr.bucket W i)) / W
noncomputable def marker (W i : ℕ) := tally (tr.w W) (tr.bucket W i) + tr.cell W i
noncomputable def header (W : ℕ) := joinCode (2^(B+(B+1))) (orderedCode (B+1) (tr.bucket W))
  (orderedCode (B+1) (tr.marker W))

theorem bucket_le (hp : 0 < W) (i : ℕ) : tr.bucket W i ≤ i := by
  rw [bucket,Nat.div_le_iff_le_mul_add_pred hp]
  exact (tr.z_le W i).trans (Nat.le_add_right _ _)

theorem bucket_mono (W : ℕ) : Monotone (tr.bucket W) :=
  fun _ _ h => Nat.div_le_div_right (tr.z_mono W h)

theorem cell_lt (hp : 0 < W) (i : ℕ) : tr.cell W i < tr.w W (tr.bucket W i) := by
  rw [cell,Nat.div_lt_iff_lt_mul hp,mul_comm _ W]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hp) (Nat.succ_pos _)

theorem marker_lt (hp : 0 < W) (i : ℕ) :
    tr.marker W i < tally (tr.w W) (tr.bucket W i+1) := by
  simp only [marker,tally,sum_range_succ]
  exact Nat.add_lt_add_left (tr.cell_lt hp i) _

theorem marker_mono (hp : 0 < W) : Monotone (tr.marker W) := by
  intro i j h
  rcases (tr.bucket_mono W h).eq_or_lt with he|hl
  · have hh := tr.z_mono W h
    have hi := Nat.div_add_mod (tr.z W i) W
    have hj := Nat.div_add_mod (tr.z W j) W
    change tr.z W i / W = tr.z W j / W at he
    rw [he] at hi
    have hm : tr.z W i % W ≤ tr.z W j % W := by omega
    change tr.bucket W i = tr.bucket W j at he
    rw [marker,marker,cell,cell,he]
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ hm)) _
  exact (tr.marker_lt hp i).le.trans ((tally_mono _ hl).trans (Nat.le_add_right _ _))

theorem bucket_code (hp : 0 < W) :
    orderedCode (B+1) (tr.bucket W) < 2^(B+(B+1)) :=
  ordered_lt (fun _ _ h _ => tr.bucket_mono W h)
    fun i hi => (tr.bucket_le hp i).trans (Nat.le_of_lt_succ hi)

theorem header_lt (hp : 0 < W) : tr.header W < 2^(7*B+6) := by
  have h : orderedCode (B+1) (tr.marker W) < 2^(4*(B+1)+(B+1)) := by
    refine ordered_lt (fun _ _ h _ => tr.marker_mono hp h) ?_
    intro i hi
    refine (tr.marker_lt hp i).le.trans ((tally_mono _ ?_).trans (weight_sum _ B))
    have := tr.bucket_le hp i
    omega
  have hh := join_lt (tr.bucket_code hp) h
  rw [← pow_add,show B+(B+1)+(4*(B+1)+(B+1)) = 7*B+6 by omega] at hh
  exact hh

end Trace
end ChainLengths
