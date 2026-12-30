module

public import Proofs.PathLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Division by the energy of the time envelope removes the history length. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers Clock
open scoped Classical
variable {I : Type} [Fintype I] {c : ℝ} {p : ℕ → Vec I} {L : ℕ}

def length (L : ℕ) := 6*L+1
def gain (L : ℕ) := (Real.sqrt (power (length L) (packet L 0)))⁻¹

theorem gain_spec (hL : 2 ≤ L) :
    (gain L)^2 * power (length L) (packet L 0)=1 ∧
    (gain L)^2 * length L ≤ 7 := by
  have hh : (L:ℝ) ≤ power (length L) (packet L 0) := packet_lower (by omega) (by unfold length;omega)
  have he : (0:ℝ) < power (length L) (packet L 0) := lt_of_lt_of_le (by positivity) hh
  rw [gain,inv_pow,Real.sq_sqrt he.le,inv_mul_cancel₀ he.ne',inv_mul_le_iff₀ he]
  unfold length at *
  push_cast
  constructor
  · rfl
  linarith [show (2:ℝ) ≤ L by exact_mod_cast hL]

def inputState (L : ℕ) (p : ℕ → Vec I) := gain L • history L (length L) p

theorem Track.local_read (h : Track p c) (hL : 2 ≤ L) (j : Fin (length L)) :
    let v := history L (length L) p
    let r := path _ I v-c • v
    |dot (line v j) (line r j)| ≤ firstErr L ∧ dot (line r j) (line r j) ≤ secondErr L c := by
  intro v r
  have hr : line r j = line (path _ I v) j - c • line v j := rfl
  rw [hr]
  have hj : j.val < 6*L+1 := j.isLt
  by_cases he : j.val=0 ∨ j.val=6*L
  · unfold v length
    rw [boundary_zero hL p j he,history_zero hL p j (by omega)]
    simpa using h.positive L
  let t := j.val-1
  have ht : j.val=t+1 := by unfold t;omega
  have ht' : t+2<length L := by unfold length t;omega
  rw [interior_line v j ht ht']
  unfold v
  simp only [history_line,ht]
  exact h.local_bound L t

theorem Track.read (h : Track p c) (hL : 2 ≤ L) :
    let v := inputState L p
    let r := path _ I v-c • v
    |dot v r| ≤ 7*firstErr L ∧ dot r r ≤ 7*secondErr L c := by
  intro v r
  let u := history L (length L) p
  let w := path _ I u-c • u
  have hr : r = gain L • w := by unfold r v inputState w u;rw [map_smul,smul_comm c,smul_sub]
  have h₁ : |dot u w| ≤ length L*firstErr L := by
    rw [dot_lines]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (s:=univ) (fun j _ => (h.local_read hL j).1)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₂ : dot w w ≤ length L*secondErr L c := by
    rw [dot_lines]
    refine (sum_le_sum (s:=univ) (fun j _ => (h.local_read hL j).2)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change |dot (gain L • u) r| ≤ _ ∧ _
  rw [hr,dot_scale,scale_right,dot_scale,scale_right,←mul_assoc,←mul_assoc,←sq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have he (x : ℝ) (hx : 0 ≤ x) : gain L^2*(length L*x) ≤ 7*x := by
    rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (gain_spec hL).2 hx
  exact ⟨(mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans (he _ (h.positive _).1),
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans (he _ (h.positive _).2)⟩

end DirectProduct.Counting
