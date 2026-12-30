module

public import Proofs.EvenFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compressing polynomial amplitudes onto a selected subset. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Even
open Finset Code Barrier
open scoped Classical symmDiff

variable {A : Type} [Fintype A] [Nonempty A] {q : ℕ}

theorem low_hat (i : A) (hn : Fintype.card A ≤ 2*q)
    {S : Finset ↥(half A)} {b : ℝ} (hb : 0 ≤ b)
    (hu : restricted (frame i q) S b) (v : Vec (Cube A)) :
    let z := zeroOff (lift S) v
    ∑ s ∈ (high A q)ᶜ,hat z s ^ 2 ≤ (1+b)/2 * 2^Fintype.card A * inner z z := by
  let z := zeroOff (lift S) v
  have hh (s : Finset A) : hat z (sᶜ) = hat z s := by
    unfold z hat
    rw [lifted_sum,lifted_sum]
    exact sum_congr rfl fun x _ => by rw [agree]
  have pa := paired_sum i hn (fun s => hat z s ^ 2) (fun s => by rw [hh])
  have pb := sum_add_sum_compl (high A q) (fun s => hat z s ^ 2)
  have he : (∑ s,hat z s ^ 2) = 2^Fintype.card A * inner z z := by
    simp only [sq];exact parseval z
  have ht := restricted_hat i hb hu v
  have hc : (2:ℝ) * #(half A) = 2^Fintype.card A := by exact_mod_cast half_size (A:=A)
  dsimp only at ht ⊢
  unfold z at *
  linarith only [ht,pa,pb,he,congrArg (fun r => r*b*inner (zeroOff (lift S) v)
    (zeroOff (lift S) v)) hc]

omit [Nonempty A] in
theorem cross_hat (v z : Vec (Cube A)) :
    ∑ s,hat z s * hat v s = 2^Fintype.card A * inner z v := by
  have h := parseval (z+v)
  simp only [hat,add_right,add_left,add_mul,mul_add,sum_add_distrib,symm v z] at h
  have k : ∑ s,hat v s * hat z s = ∑ s,hat z s * hat v s := by
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have f := parseval z
  have g := parseval v
  unfold hat at *
  linarith

theorem compress (i : A) (hn : Fintype.card A ≤ 2*q)
    {S : Finset ↥(half A)} {b : ℝ} (hb : 0 ≤ b)
    (hu : restricted (frame i q) S b) {v : Vec (Cube A)} (hv : v ∈ low A (q+1)) :
    ∑ x ∈ lift S,v x * v x ≤ (1+b)/2 * inner v v := by
  let z := zeroOff (lift S) v
  let N := (2:ℝ)^Fintype.card A
  have hp : 0 < N := by unfold N;positivity
  have e : inner z z = ∑ x ∈ lift S,v x * v x := by simp [z,inner,zeroOff]
  have ez : inner z v = inner z z := by rw [e];simp [z,inner,zeroOff]
  have he : (∑ s ∈ (high A q)ᶜ,hat z s * hat v s) = N * inner z z := by
    rw [←ez,←show (∑ s,hat z s * hat v s) = N * inner z v from cross_hat v z]
    apply sum_subset (subset_univ _)
    intro s _ hs
    have hh : q < #s := (mem_filter.mp (notMem_compl.mp hs)).2
    rw [Code.vanishing hv hh,mul_zero]
  have hl : (∑ s ∈ (high A q)ᶜ,hat v s ^ 2) ≤ N * inner v v := by
    rw [←show (∑ s,hat v s * hat v s) = N * inner v v from parseval v]
    simp only [←sq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hc := sum_mul_sq_le_sq_mul_sq (high A q)ᶜ (hat z) (hat v)
  rw [he] at hc
  rw [←e]
  rcases (pos z).eq_or_lt with hz|hz
  · rw [←hz];exact mul_nonneg (by positivity) (pos v)
  have ht : (∑ s ∈ (high A q)ᶜ,hat z s ^ 2) ≤ (1+b)/2 * N * inner z z :=
    low_hat i hn hb hu v
  have hh := hc.trans (mul_le_mul ht hl (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hp 2) hz)
  linarith only [hh]

end ParityComposition.Even
