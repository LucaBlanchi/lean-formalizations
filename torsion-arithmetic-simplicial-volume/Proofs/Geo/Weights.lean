module

public import Proofs.Geo.LayerBound

/-! Finite evaluation of the geometric weights on linear tails. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def W (r : ℝ) : ℕ → (ℕ → ℝ) → ℝ → ℝ := fun n f b => match n with
  | Nat.zero => (1-r)*f 0+b
  | n+1 => (1-r)^2*f 1 + r*W r n (fun i => f (i+1)) b

lemma W_mono (r : ℝ) (hr : 0 ≤ r) (ht : r ≤ 1) (n : ℕ) {f g : ℕ → ℝ}
    (h : ∀ i, f i ≤ g i) {b c : ℝ} (q : b ≤ c) : W r n f b ≤ W r n g c := by
  induction n generalizing f g with
  | zero => exact add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr ht)) q
  | succ n ih =>
    rw [W,W]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (ih (fun _ => h _)) hr)

lemma W_add (r : ℝ) (n : ℕ) (f g : ℕ → ℝ) (b c : ℝ) :
    W r n (fun i => f i + g i) (b+c) = W r n f b + W r n g c := by
  induction n generalizing f g with
  | zero => simp [W];ring
  | succ n ih =>
    rw [W,W,W,ih]
    ring

lemma W_sum (r : ℝ) (n : ℕ) (f : I → ℕ → ℝ) (b : I → ℝ) :
    W r n (fun i => ∑ j, f j i) (∑ j, b j) = ∑ j, W r n (f j) (b j) := by
  induction n generalizing f with
  | zero => simp only [W,sum_add_distrib,mul_sum]
  | succ n ih =>
    simp only [W,ih (fun j i => f j (i+1)),sum_add_distrib,mul_sum]

lemma W_line (r : ℝ) (n : ℕ) (a b : ℝ) :
    W r n (fun i => i*b+a) b = (1-r)*a+b := by
  induction n generalizing a with
  | zero => simp [W]
  | succ n ih =>
    rw [W,show (fun i : ℕ => ↑(i+1:ℕ)*b+a) = (fun i : ℕ => (i:ℝ)*b+(b+a)) by
      funext i;push_cast;ring,ih]
    push_cast;ring

end Profile

end CapVolume
