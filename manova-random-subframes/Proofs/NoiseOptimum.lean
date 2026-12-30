module

public import Proofs.NoisePartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

theorem lower_exp (hf : Regular F k) (hk : k ≤ Fintype.card ι)
    (hj : j ≤ k) (hr : 0 ≤ ρ) :
    k.choose j * exp (ave (volume F) j - ave (fun S => log (mass F ρ S)) k) ≤
      ave (fun S => inside (minor F) j S / mass F ρ S) k := by
  let t := ave (volume F) j - ave (fun S => log (mass F ρ S)) k
  have he := ave_le (k:=k) (fun _ hs => local_exp hf hk hs hj t hr)
  rw [ave_mul,ave_sub,ave_add,inside_mean _ hj hk,ave_const hk,ave_mul,ave_add,ave_const hk] at he
  refine le_trans (le_of_eq ?_) he
  unfold t
  ring

theorem lower_partition (hf : Regular F k) (hu : ∀ i, (Fᴴ*F) i i=1)
    (hr : 0 ≤ ρ) (hk : 0 < k) (hm : k ≤ Fintype.card κ) (hn : Fintype.card κ ≤ Fintype.card ι) :
    (∑ j ∈ range (k+1), ρ^j * (k.choose j * ideal (Fintype.card κ) (Fintype.card ι) j)) ≤
      exp (ave (fun S => log (mass F ρ S)) k + k * excess F k) := by
  let a := ave (fun S => log (mass F ρ S)) k
  let t := a + k * excess F k
  have hd := excess_pos hf hm hn hu hk
  have hN := hm.trans hn
  have hw (j) (hj : j ≤ k) :
      ideal (Fintype.card κ) (Fintype.card ι) j / exp t ≤
      exp (ave (volume F) j - a) := by
    have hc := ideal_pos (hk.trans_le hm) hn (hj.trans hm)
    rw [←exp_log hc,←exp_sub,exp_le_exp]
    unfold t
    linarith only [ideal_floor hf hm hn hj,
      mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ k by exact_mod_cast hj) hd]
  rw [←div_le_one (exp_pos t),Finset.sum_div]
  have hbound := sum_le_sum (s:=range (k+1)) (fun j hj =>
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (hw j (Nat.le_of_lt_succ (mem_range.mp hj))) (Nat.cast_nonneg (α:=ℝ) (k.choose j))).trans
      (lower_exp hf hN (Nat.le_of_lt_succ (mem_range.mp hj)) hr)) (pow_nonneg hr j))
  simp only [←mul_div_assoc] at hbound
  refine hbound.trans_eq ?_
  simp_rw [←ave_mul,←ave_sum]
  refine (ave_congr (g:=fun _ => 1) (fun S hs => ?_)).trans (ave_const hN 1)
  simp_rw [←mul_div_assoc,←Finset.sum_div]
  rw [←partition F ρ hs,div_self (mass_pos F hr S).ne']

/-- The gap to any competing matrix at fixed size is at most the logarithmic excess.
This works up to the square sample k = m, without a rank condition on the competitor. -/
theorem optimum (F G : Matrix κ ι ℂ) (k : ℕ) (ρ : ℝ)
    (hr : 0 ≤ ρ) (hk : 0 < k) (hm : k ≤ Fintype.card κ) (hn : Fintype.card κ ≤ Fintype.card ι)
    (hu : ∀ i, (Fᴴ*F) i i=1) (hf : Regular F k) (hG : rt (Gᴴ*G) = Fintype.card ι) :
    uniformCapacity k G ρ - uniformCapacity k F ρ ≤ excess F k := by
  let : Nonempty κ := Fintype.card_pos_iff.mp (hk.trans_le hm)
  have he := (upper_partition hG hr hm hn).trans (lower_partition hf hu hr hk hm hn)
  rw [exp_le_exp] at he
  rw [uniformCapacity,uniformCapacity,←sub_div,div_le_iff₀ (by positivity)]
  unfold mass at he
  unfold logPower
  linarith only [he]

end Noise

end ManovaMoments
