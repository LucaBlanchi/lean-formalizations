module
public import Proofs.Radial
public import Proofs.Quotient
@[expose] public section
noncomputable section
namespace Cheeger.Speed
open Finset Classical Filter

def V (n : ℕ) (g : F × F) := sq (1/2) n g.1 + sq (2/5) n g.2

theorem drift (n : ℕ) (g : F × F) :
    (∑ s ∈ S, V (n+1) (s*g)) / S.card ≤ V n g + 2 := by
  rw [size_S,S,sum_product]
  simp only [V,Prod.fst_mul,Prod.snd_mul,sum_add_distrib,sum_const,nsmul_eq_mul,size_lazy,size,
    ← mul_sum]
  push_cast
  linarith [fast n g.1,slow n g.2]

theorem S_pos : S.Nonempty := card_pos.mp (by rw [size_S]; decide)

theorem second (n : ℕ) : mean S n (V n) ≤ 2*n := by
  induction n with
  | zero => simp [mean,V,sq,len]
  | succ n ih =>
    rw [mean]
    refine le_trans (mean_mono S n (drift n)) ?_
    have h := mean_affine S S_pos n (V n) 1 2
    simp only [one_mul] at h
    rw [h,Nat.cast_succ]; linarith

theorem control (n : ℕ) (z : F × F) (L : ℕ) (hl : len z.1 ≤ L)
    (hu : L ≤ max (len z.1) (len z.2) + 1) :
    ((L:ℝ) - n/2)^2 ≤ 2*V n z + 2 := by
  unfold V sq
  have l : (len z.1 : ℝ) ≤ L := by exact_mod_cast hl
  have u : (L : ℝ) ≤ max (len z.1 : ℝ) (len z.2 : ℝ) + 1 := by exact_mod_cast hu
  let a := (len z.1 : ℝ) - 1/2*n
  let b := (len z.2 : ℝ) - 2/5*n
  change _ ≤ 2*(a^2+b^2)+2
  rcases le_total (L:ℝ) (n/2) with e|e
  · have hh : (L:ℝ)-n/2 ≥ a := by unfold a; linarith
    nlinarith [sq_nonneg a,sq_nonneg b]
  rcases le_max_iff.mp (sub_le_iff_le_add.mpr u) with p|p
  · have hh : (L:ℝ) - n/2 ≤ a+1 := by unfold a; linarith
    nlinarith [sq_nonneg (a-1),sq_nonneg b]
  have hh : (L:ℝ)-n/2 ≤ b+1 := by unfold b; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  nlinarith [sq_nonneg (b-1),sq_nonneg a]

theorem error (f : F × F → ℕ) (l : ∀ z, len z.1 ≤ f z)
    (u : ∀ z, f z ≤ max (len z.1) (len z.2) + 1) (n : ℕ) :
    (mean S n (fun z => f z) - n/2)^2 ≤ 4*n + 2 := by
  let m := mean S n (fun z => f z)
  have h (z : F × F) : 2*(m-n/2)*(f z) + ((n/2)^2 - m^2) ≤ 2*V n z + 2 := by
    nlinarith [control n z (f z) (l z) (u z),sq_nonneg ((f z : ℝ)-m)]
  have hh := mean_mono S n h
  rw [mean_affine S S_pos,mean_affine S S_pos] at hh
  unfold m at hh
  linarith [second n]

end Cheeger.Speed
