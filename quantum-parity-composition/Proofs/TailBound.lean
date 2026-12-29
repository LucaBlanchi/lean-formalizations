module
public import Proofs.GapFinite
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary binomial estimates by comparing consecutive masses. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


open Real

variable {n k i : ℕ}

theorem middle_count (n : ℕ) :
    2^n ≤ (n+1)*n.choose (n/2) := by
  have g := sum_le_sum (s:=range (n+1)) fun k _ => Nat.choose_le_middle k n
  simpa only [Nat.sum_range_choose,sum_const,card_range,smul_eq_mul] using g

theorem decreasing (t : n ≤ 2*k+1) (h : k ≤ i) :
    n.choose i ≤ n.choose k := by
  induction i, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i e ih =>
    refine le_trans ?_ ih
    apply le_of_mul_le_mul_right _ (Nat.succ_pos i)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)

theorem tail_counts (h : n ≤ 2*q) :
    n.choose (q+1) ≤ #{s : Finset (Fin n) | q < #s} ∧
      #{s : Finset (Fin n) | q < #s} ≤ (n+1)*n.choose (q+1) := by
  let T : Finset (Finset (Fin n)) := {s | q < #s}
  constructor
  · have e : powersetCard (q+1) (univ : Finset (Fin n)) ⊆ T := by
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _,(mem_powersetCard.mp hs).2.symm ▸ (Nat.lt_succ_self _)⟩
    simpa [T] using card_le_card e
  have e : Set.MapsTo Finset.card (↑T : Set (Finset (Fin n))) ↑(range (n+1)) := by
    intro s _
    have := card_le_univ s
    rw [Fintype.card_fin] at this
    exact mem_range.mpr (by omega)
  change #T ≤ _
  rw [card_eq_sum_card_fiberwise e]
  have b (j : ℕ) : #{s ∈ T | #s = j} ≤ n.choose (q+1) := by
    by_cases hj : q < j
    · have k : {s ∈ T | #s = j} ⊆ powersetCard j (univ : Finset (Fin n)) :=
        fun s hs => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hs).2⟩
      have u := card_le_card k
      rw [card_powersetCard,card_univ,Fintype.card_fin] at u
      exact u.trans (decreasing (by omega) hj)
    have z : {s ∈ T | #s = j} = ∅ := by
      ext s
      simp only [mem_filter,T,mem_univ,true_and,notMem_empty,iff_false]
      omega
    simp [z]
  simpa using sum_le_sum (s:=range (n+1)) (fun j _ => b j)

theorem ratio (a : n/2 ≤ i) (b : i ≤ q) (e : q < n) :
    (n-q:ℝ)*(log (n.choose i)-log (n.choose (i+1))) ≤ 2*(i:ℝ)+1-n ∧
      2*(i:ℝ)+1-n ≤ (q+1:ℝ)*(log (n.choose i)-log (n.choose (i+1))) := by
  have pi : 0 < (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have ps : 0 < (n.choose (i+1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have eq : (n.choose (i+1):ℝ)*(i+1) = n.choose i*(n-i:ℝ) := by
    rw [← Nat.cast_sub (by omega : i ≤ n)]
    exact_mod_cast Nat.choose_succ_right_eq n i
  have y : 0 < (n-i:ℝ) := sub_pos.mpr (by exact_mod_cast (show i<n by omega))
  have z : 0 < (i+1:ℝ) := by positivity
  have u := congrArg log eq
  rw [log_mul ps.ne' z.ne',log_mul pi.ne' y.ne'] at u
  have l : log (n.choose i) - log (n.choose (i+1)) = log (i+1:ℝ)-log (n-i:ℝ) := by linarith
  rw [l]
  have p := Real.log_le_log y (show (n-i:ℝ) ≤ i+1 by
    linarith [show (n:ℝ) ≤ 2*i+1 by exact_mod_cast (show n ≤ 2*i+1 by omega)])
  have w : (i:ℝ) ≤ q := by exact_mod_cast b
  constructor
  · have t := log_le_sub_one_of_pos (div_pos z y)
    rw [log_div z.ne' y.ne',le_sub_iff_add_le,le_div_iff₀ y] at t
    nlinarith
  have t := log_le_sub_one_of_pos (div_pos y z)
  rw [log_div y.ne' z.ne',le_sub_iff_add_le,le_div_iff₀ z] at t
  nlinarith

theorem telescope (a : n/2 ≤ k) (b : k ≤ q+1) (e : q < n) :
    let Δ := log (n.choose (n/2))-log (n.choose k)
    let X := ((2*(k:ℝ)-n)^2 - (2*((n/2:ℕ):ℝ)-n)^2)/4
    (n-q:ℝ)*Δ ≤ X ∧ X ≤ (q+1:ℝ)*Δ := by
  induction k, a using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    obtain ⟨l,r⟩ := ih (by omega)
    obtain ⟨u,v⟩ := ratio h (show k ≤ q by omega) e
    dsimp only
    push_cast
    constructor <;>linarith

end Code
end ParityComposition
