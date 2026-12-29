module

public import Proofs.Downdate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℝ}

def coin (p : ℝ) (i : ι) (b : Bits ι) := if b i then p-1 else p

def diff (p : ℝ) (f : Bits ι → ℝ) (i : ι) :=
  E p (fun b => f (update b i false) - f (update b i true))

def firstOrder (p : ℝ) (f : Bits ι → ℝ) (b : Bits ι) :=
  ∑ i, diff p f i * coin p i b

theorem E_coin (p : ℝ) (f : Bits ι → ℝ) (i : ι) :
    E p (fun b => coin p i b*f b) = p*(1-p)*diff p f i := by
  rw [←E_smooth p i,diff,←E_mul]
  congr 1; funext b
  simp [coin]; ring

theorem E_first (p : ℝ) (f g : Bits ι → ℝ) :
    E p (fun b => firstOrder p f b * g b) = p*(1-p)*(∑ i, diff p f i*diff p g i) := by
  simp only [firstOrder,sum_mul,E_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,E_mul,E_coin]
  ring

theorem diff_first (p : ℝ) (f : Bits ι → ℝ) (i : ι) :
    diff p (firstOrder p f) i = diff p f i := by
  have he (b : Bits ι) : firstOrder p f (update b i false) - firstOrder p f (update b i true) =
      diff p f i := by
    rw [firstOrder,firstOrder,←sum_sub_distrib,sum_eq_single i]
    · simp [coin];ring
    · intro j _ hj
      simp [coin,hj]
    · simp
  rw [diff]
  simp only [he,E_const]

theorem bessel (hp : Density p) (f : Bits ι → ℝ) (a : ℝ) :
    p*(1-p)*(∑ i, (diff p f i)^2) ≤ E p (fun b => (f b - a)^2) := by
  let g (b : Bits ι) := f b-a
  have he := E_mono hp (f:=fun b => 2 * (firstOrder p g b*g b) -
    firstOrder p g b * firstOrder p g b) (g:=fun b => g b^2) (fun b => by nlinarith [sq_nonneg (g b-firstOrder p g b)])
  have hu (i : ι) : diff p g i = diff p f i := by simp [diff,g]
  rw [E_sub,E_mul,E_first,E_first] at he
  simp only [diff_first,hu,←sq] at he
  change _ ≤ E p (fun b => g b^2)
  linarith

end ManovaMoments
