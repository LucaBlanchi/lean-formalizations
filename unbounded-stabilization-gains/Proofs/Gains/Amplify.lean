module

public import Proofs.Gains.Box
import Mathlib.Tactic.Linarith

/-! Amplify the cost obstruction and pass to the first product prefix
attaining a prescribed gain. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {i s k g : ℕ} {P : Coord → ℕ}

lemma force_large (h : 300000*(g+1) ≤ k) :
    let P := data (5*k) k
    let n := num P (range k)
    stableLength n + g < length n := by
  let s := 5*k
  let P := data s k
  let M := scale s k
  have p := params (Subset.refl (range k)) (show 4*(range k).card ≤ s by rw [card_range];unfold s;omega)
  have f := p.stable
  rw [card_range] at f
  change stableLength (num P (range k)) + g < length (num P (range k))
  change stableLength (num P (range k)) = _ at f
  rw [f]
  by_contra! len
  have big : 4*margin s+s+10 ≤ M := (stride_large s).2.trans (scale_le s k)
  have size : 4*k+g ≤ s := by unfold s;omega
  have cost : ∑ i ∈ range k, (P (i,2)+P (i,3)) ≤ base P (range k)+0+4*(range k).card+g +
      (range k).card*(2*margin s) + (Reps.waste 10*g+2)*(2*(10*M)) :=
    p.board.charge_bound (g:=g) (h:=0) (show 4*(range k).card+g ≤ s by simpa using size)
      (show margin s < M by omega) (by
        change length (2^0 * num P (range k)) ≤ base P (range k)+0+4*(range k).card+g
        simpa [P] using len)
  have up : base P (range k) ≤ (range k).card * (12*M) := max_base (Subset.refl _) s
  rw [card_range] at up cost
  rw [show Reps.waste 10 = 12962 by unfold Reps.waste Reps.loss;norm_num] at cost
  have l : k*(14*M) ≤ _ := min_sum s k
  have low : 4*k+g ≤ M := by omega
  have cap := Nat.mul_le_mul_left k (show 4*margin s ≤ M by omega)
  have extra := Nat.mul_le_mul_right M h
  have mp : 0 < M := by omega
  change k*(14*M) ≤ ∑ i ∈ range k, (P (i,2)+P (i,3)) at l
  linarith only [up,cost,l,low,cap,extra,mp,Nat.zero_le (g*M)]

lemma grow (h : ∀ l ≤ i, Cone P l) :
    length (num P (range (i+1))) ≤ length (num P (range i))+height P i+5 := by
  have g := h i le_rfl
  have pos := (product_lengths (P:=P) (I:=range i) (fun l hl => h _ (mem_range.mp hl).le)).1.pos
  have r : Reaches (value (param P i)) (bits (param P i) + 5) := first_chain _ _ _ _
  rw [g.bits_eq] at r
  have step := ((minimal pos).product r).le
  rw [num,prod_range_succ,←add_assoc] at *
  exact step

lemma prefix_gain (h : 300000*(g+1) ≤ k) :
    ∃ i ≤ k, let n := num (data (5*k) k) (range i)
             length n = stableLength n + g := by
  let P := data (5*k) k
  let n (i : ℕ) := num P (range i)
  have paramsAt (i : ℕ) (u : i ≤ k) :
      Parameters P (range i) (5*k) (scale (5*k) k) :=
    params (range_mono u) (by rw [card_range];omega)
  have eq (i : ℕ) (u : i ≤ k) : stableLength (n i) = base P (range i) + 4*i := by
    simpa [n] using (paramsAt i u).stable
  have ex : ∃ i : ℕ, stableLength (n i) + g ≤ length (n i) := ⟨k,(force_large h).le⟩
  let i := Nat.find ex
  have l : i ≤ k := Nat.find_min' ex (show stableLength (n k) + g ≤ length (n k) from (force_large h).le)
  have t : stableLength (n i) + g ≤ length (n i) := Nat.find_spec ex
  refine ⟨i,l,le_antisymm ?_ t⟩
  cases e : i with
  | zero =>
    have u := (product_lengths (paramsAt 0 (Nat.zero_le _)).cone).1.le
    simpa [base,n,P] using u.trans (show base P (range 0)+5*(range 0).card ≤ stableLength (n 0)+g by simp [base])
  | succ m =>
    have prev := Nat.find_min ex (show m < Nat.find ex by change m < i;omega)
    have mk : m+1 ≤ k := by omega
    have pos := grow (i:=m) (P:=P) (fun r hr => (paramsAt (m+1) mk).cone r (mem_range.mpr (Nat.lt_succ_of_le hr)))
    have step : base P (range (m+1)) = base P (range m)+height P m := sum_range_succ _ _
    change length (n (m+1)) ≤ stableLength (n (m+1))+g
    change length (n (m+1)) ≤ length (n m)+height P m+5 at pos
    rw [eq _ mk,step]
    rw [eq _ (by omega)] at prev
    omega

end ChainLengths.Gains
