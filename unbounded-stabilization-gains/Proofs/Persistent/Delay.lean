module

public import Proofs.Persistent.Price
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Translate the strict integral length bound into a positive
fraction of the stable excess and locate the first minimizing shift. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {k b d s M A h N D n : ℕ} {P : Coord → ℕ} {η : ℝ}

def Good (η c : ℝ) (N d n : ℕ) :=
  Odd n ∧ 2^N ≤ n ∧ n < 2^(N+1) ∧ stableLength n = N+d ∧
  (∀ h : ℕ, (h:ℝ) ≤ (1-η)*N →
    (stableLength (2^h*n):ℝ) + c*d ≤ (length (2^h*n):ℝ)) ∧
  ∃ j : ℕ, (1-η)*N < (j:ℝ) ∧ j < N ∧
    IsLeast {i : ℕ | length (2^i*n) = stableLength n + i} j

lemma stable_scaled (p : 0 < n) (h : ℕ) : stableLength (2^h*n) = stableLength n + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',mul_assoc,stable_double (by positivity),ih]
    omega

lemma to_fraction (p : 0 < n) (l : 0 < D) (e : stableLength n = N+d)
    (a : N+h+d+d/D < length (2^h*n)) :
    (stableLength (2^h*n):ℝ) + 1/(D:ℝ)*d ≤ (length (2^h*n):ℝ) := by
  have t : d ≤ (d/D+1)*D := by
    have := Nat.mod_lt d l
    have := Nat.mod_add_div d D
    rw [add_mul,one_mul,mul_comm (d/D)]
    omega
  have r : 1/(D:ℝ)*d ≤ ↑(d/D)+1 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    exact_mod_cast t
  rw [stable_scaled p,e]
  have z : ((N+d+h:ℕ):ℝ)+(↑(d/D:ℕ)+1) ≤ (length (2^h*n):ℝ) := by
    exact_mod_cast (show N+d+h+(d/D+1) ≤ length (2^h*n) by omega)
  exact (add_le_add le_rfl r).trans z

lemma Window.good (p : Window P A k b M)
    (a : Padded P (range k) (extra k b) (budget k) (A+15) M)
    (g : b ≤ 3) (l : cost A ≤ k) (f : 4*margin (budget k)+10 ≤ M)
    (e : top P (range k) (extra k b) = N) (save : 100 ≤ η*A) :
    Good η (1/(cost A:ℝ)) N (4*k+b) (integer P (range k) (extra k b)) := by
  have t := cost_lo A
  have sh := a.shell
  have st := a.stable
  rw [e] at sh
  rw [e,card_range,card_extra] at st
  let n := integer P (range k) (extra k b)
  have pos : 0 < n := lt_of_lt_of_le (by positivity) sh.1
  have hard := fun h => p.expensive (h:=h) a g l f e save
  refine ⟨a.odd,sh.1,sh.2,st,fun h early => to_fraction pos (by omega) st (hard h early),?_⟩
  let S := {i : ℕ | length (2^i*n) = stableLength n + i}
  obtain ⟨m,hm,eq⟩ := a.earlier ⟨0,mem_range.mpr (by omega)⟩
  rw [e] at hm
  have u : m ∈ S := eq
  have z := Nat.sInf_mem (show S.Nonempty from ⟨m,u⟩)
  refine ⟨sInf S,?_,lt_of_le_of_lt (Nat.sInf_le u) hm,⟨z,fun _ y => Nat.sInf_le y⟩⟩
  by_contra! early
  have w := hard _ early
  change length (2^sInf S*integer P (range k) (extra k b)) =
    stableLength (integer P (range k) (extra k b)) + sInf S at z
  rw [st] at z
  have := Nat.zero_le ((4*k+b)/cost A)
  omega

end ChainLengths.Gains
