module

public import Proofs.Persistent.Scale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The losses from shared intervals are absorbed by keeping the
claimed gain small compared with the number of copies. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {k b d s R M A h N D W : ℕ} {P : Coord → ℕ} {η : ℝ}

def denom (W R : ℕ) := 100*(W+2)*(R+1)
def cost (A : ℕ) := denom (Reps.waste (A+15)) (A+15)
def budget (k : ℕ) := 5*k+10

lemma denom_lo (W R : ℕ) : 100 ≤ denom W R :=
  (Nat.le_mul_of_pos_right _ (by omega : 0 < W+2)).trans (Nat.le_mul_of_pos_right _ (by omega))

lemma cost_lo (A : ℕ) : 100 ≤ cost A := denom_lo _ _

lemma trade (g : b ≤ 3) (l : denom W R ≤ k) :
    b+(4*k+b)/denom W R ≤ k ∧
    (W*(b+(4*k+b)/denom W R)+2)*(2*R) ≤ k := by
  let D := denom W R
  let t := b+(4*k+b)/D
  have m : 100 ≤ D := denom_lo _ _
  have lt : D*(t+1) ≤ 11*k := by
    unfold t
    rw [mul_add,mul_add,mul_one]
    have := Nat.mul_div_le (4*k+b) D
    have := Nat.mul_le_mul_left D g
    change D ≤ k at l
    omega
  have a := (Nat.mul_le_mul_right _ m).trans lt
  have c : 50*((W*t+2)*(2*R)) ≤ D*(t+1) := by
    unfold D denom
    ring_nf;omega
  change t ≤ k ∧ (W*t+2)*(2*R) ≤ k
  omega

lemma slack (g : b ≤ 3) (l : cost A ≤ k) (p : 4*margin (budget k)+10 ≤ M)
    (lo : k*(A*M) ≤ N) (up : N ≤ k*(A*M+35*M)) (save : 100 ≤ η*A)
    (early : (h:ℝ) ≤ (1-η)*N) :
    let j := b+(4*k+b)/cost A
    N+h+4*k+j+k*(2*margin (budget k)) + (Reps.waste (A+15)*j+2)*(2*((A+15)*M)) <
      k*(2*(A*M)+10*M) := by
  intro j
  have pos : 0 < η := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg A)
    linarith
  have q : h+100*(k*M) ≤ N := by
    have t : 100*((k:ℝ)*M) ≤ η*N := calc
      _ ≤ η*A*(k*M) := mul_le_mul_of_nonneg_right save (by positivity)
      _ = η*(k*(A*(M:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast lo) pos.le
    exact_mod_cast (show (h:ℝ)+100*(k*M) ≤ N by linarith)
  have f : j ≤ k ∧ (Reps.waste (A+15)*j+2)*(2*(A+15)) ≤ k := trade g l
  have a : 4*k+j ≤ k*M := by
    have := Nat.mul_le_mul_left k (by omega : 5 ≤ M)
    omega
  have z : k*(2*margin (budget k)) ≤ k*M := Nat.mul_le_mul_left k (by omega)
  have e : (Reps.waste (A+15)*j+2)*(2*((A+15)*M)) ≤ k*M := by
    rw [←mul_assoc 2,←mul_assoc]
    exact Nat.mul_le_mul_right _ f.2
  have t := (cost_lo A).trans l
  have positive : 0 < k*M := Nat.mul_pos (by omega) (by omega)
  rw [mul_add k (2*(A*M)),mul_left_comm k 2 (A*M),mul_left_comm k 10]
  rw [mul_add,mul_left_comm k 35] at up
  omega

lemma Window.expensive (p : Window P A k b M)
    (a : Padded P (range k) (extra k b) (budget k) (A+15) M)
    (g : b ≤ 3) (l : cost A ≤ k) (f : 4*margin (budget k)+10 ≤ M)
    (e : top P (range k) (extra k b) = N) (save : 100 ≤ η*A)
    (early : (h:ℝ) ≤ (1-η)*N) :
    N+h+(4*k+b)+(4*k+b)/cost A < length (2^h*integer P (range k) (extra k b)) := by
  obtain ⟨lo,up,t⟩ := p.bounds_top g (by have := (cost_lo A).trans l;omega)
  rw [e] at lo up
  have z := slack g l f lo up save early
  let j := b+(4*k+b)/cost A
  have v : j ≤ k := (trade g l).1
  by_contra! r
  have u := a.board.charge_bound (g:=j) (h:=h)
    (show 4*(range k).card+j ≤ budget k by rw [card_range];unfold budget;omega)
    (show margin (budget k) < M by omega)
    (show length (2^h*integer P (range k) (extra k b)) ≤
      top P (range k) (extra k b)+h+4*(range k).card+j by rw [e,card_range];unfold j;omega)
  change ∑ i ∈ range k, (P (i,2)+P (i,3)) ≤ top P (range k) (extra k b)+h+4*(range k).card+j+
    (range k).card*(2*margin (budget k))+(Reps.waste (A+15)*j+2)*(2*((A+15)*M)) at u
  rw [e,card_range] at u
  exact (not_lt_of_ge (t.trans u)) z

end ChainLengths.Gains
