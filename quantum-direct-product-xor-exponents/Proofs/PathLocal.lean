module

public import Proofs.Path
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local estimation errors. The component along the current state is
second order. The orthogonal component gains the sine of the rotation. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers Clock
open scoped Classical
variable {I : Type} [Fintype I] {c : ℝ} {p : ℕ → Vec I}

theorem packet_diff (L t : ℕ) :
    let a := packet L 0 t
    let b := packet L 0 (t+1)
    let e := packet L 0 (t+2)
    |(a-e)/2| ≤ B 1*(L:ℝ)⁻¹ ∧ |(a+e)/2-b| ≤ B 2*(L:ℝ)⁻¹^2 := by
  let x := time L 0 (t+1)
  let h := (L:ℝ)⁻¹
  have hh : 0 ≤ h := by unfold h;positivity
  have ha : time L 0 t = x+ -h := by unfold x h;rw [time_succ];ring
  have he : time L 0 (t+2) = x+h := time_succ _ _ _
  dsimp only [packet]
  rw [ha,he]
  have h₁ := taylor_wave 0 0 x h
  have h₂ := taylor_wave 0 0 x (-h)
  have h₃ := taylor_wave 0 1 x h
  have h₄ := taylor_wave 0 1 x (-h)
  norm_num [approx,abs_neg,abs_of_nonneg hh,abs_le,Nat.factorial] at h₁ h₂ h₃ h₄
  change _ ≤ B 1*h ∧ |(wave 0 (x+ -h)+wave 0 (x+h))/2-wave 0 x| ≤ B 2*h^2
  rw [abs_le,abs_le]
  constructor <;>constructor <;>linarith

theorem packet_abs (L t : ℕ) : |packet L 0 t| ≤ 1 := by
  rw [packet,wave,iteratedDeriv_zero,abs_of_nonneg pulse.nonneg]
  exact pulse.le_one

theorem Track.cos (h : Track p c) : |c| ≤ 1 := by
  have he := dot_bound (p 0) (p 1)
  rw [h.next 0,h.norm,h.norm] at he
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem Track.local_exact (h : Track p c) (a b e : ℝ) (t : ℕ) :
    let r := (1/2:ℝ) • (a • p t) + (1/2:ℝ) • (e • p (t+2)) - c • (b • p (t+1))
    dot (b • p (t+1)) r = b*c*((a+e)/2-b) ∧
    dot r r = c^2*((a+e)/2-b)^2 + (1-c^2)*((a-e)/2)^2 := by
  dsimp only
  rw [h.recurrence]
  simp only [dot_sub,sub_right,addition,add_right,dot_scale,scale_right,dot_comm (p (t+1)) (p t),
    h.norm,h.next]
  constructor <;>ring

def firstErr (L : ℕ) := B 2*(L:ℝ)⁻¹^2
def secondErr (L : ℕ) (c : ℝ) := (firstErr L)^2 + (1-c^2)*(B 1*(L:ℝ)⁻¹)^2

theorem Track.positive (h : Track p c) (L : ℕ) : 0 ≤ firstErr L ∧ 0 ≤ secondErr L c := by
  have he := (sq_le_sq.mpr (h.cos.trans (le_abs_self _)))
  have hh : 0 ≤ 1-c^2 := by linarith
  have := B_pos 2
  unfold secondErr firstErr
  constructor <;>positivity

theorem Track.local_bound (h : Track p c) (L t : ℕ) :
    let a := packet L 0 t
    let b := packet L 0 (t+1)
    let e := packet L 0 (t+2)
    let r := (1/2:ℝ) • (a • p t) + (1/2:ℝ) • (e • p (t+2)) - c • (b • p (t+1))
    |dot (b • p (t+1)) r| ≤ firstErr L ∧ dot r r ≤ secondErr L c := by
  intro a b e r
  have he : |(a-e)/2| ≤ B 1*(L:ℝ)⁻¹ ∧ |(a+e)/2-b| ≤ firstErr L := packet_diff L t
  have hu := h.local_exact a b e t
  dsimp only at hu
  unfold r
  rw [hu.1,hu.2,abs_mul,abs_mul]
  have hc : c^2 ≤ 1 := by simpa using (sq_le_sq.mpr (h.cos.trans (le_abs_self _)))
  have hb : |b| * |c| ≤ 1 := (mul_le_of_le_one_left (abs_nonneg _) (packet_abs L _)).trans h.cos
  constructor
  · exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans he.2
  exact add_le_add ((mul_le_of_le_one_left (sq_nonneg _) hc).trans
    (sq_le_sq.mpr (he.2.trans (le_abs_self _))))
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (he.1.trans (le_abs_self _))) (by linarith))

end DirectProduct.Counting
