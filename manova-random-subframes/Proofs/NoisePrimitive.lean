module

public import Proofs.Fixed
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

def b (M N x : ℝ) := log (M*(N-x)/(N*(M-x)))
def piece (A x : ℝ) := (A-x)*log ((A-x)/A)
def boundary (M N x : ℝ) := piece M x - piece N x

variable {M N A x y : ℝ}

theorem piece_deriv (ha : 0 < A) (hx : x < A) :
    HasDerivAt (piece A) (-log ((A-x)/A)-1) x := by
  have hh := (hasDerivAt_id' x).const_sub A
  have h := hh.mul ((hh.div_const A).log (div_pos (sub_pos.mpr hx) ha).ne')
  convert h using 1
  · rfl
  have := sub_pos.mpr hx
  field_simp
  ring

theorem b_eq (hm : 0 < M) (hn : M ≤ N) (hx : x < M) :
    b M N x = log ((N-x)/N) - log ((M-x)/M) := by
  have hp := hm.trans_le hn
  have hq := sub_pos.mpr hx
  have hr := sub_pos.mpr (hx.trans_le hn)
  rw [←log_div (by positivity) (by positivity),b]
  congr 1;field_simp

theorem boundary_step (hm : 0 < M) (hn : M ≤ N) (hx : x+1<M) :
    b M N x ≤ boundary M N (x+1)-boundary M N x := by
  have hd (t) (ht : t∈Set.Icc x (x+1)) :
      HasDerivAt (boundary M N) (b M N t) t := by
    have hu := ht.2.trans_lt hx
    have he := (piece_deriv hm hu).sub (piece_deriv (hm.trans_le hn) (hu.trans_le hn))
    rw [b_eq hm hn hu]
    convert he using 1
    · rfl
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (boundary M N) (b M N)
    (show x<x+1 by linarith) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  rw [show x+1-x=1 by ring,div_one] at he
  rw [←he,b,b]
  have h1 := sub_pos.mpr (ht.2.trans hx)
  have h2 := sub_pos.mpr (ht.1.trans (ht.2.trans hx))
  have h3 := sub_pos.mpr ((ht.1.trans (ht.2.trans hx)).trans_le hn)
  have h4 := hm.trans_le hn
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg hm.le h4.le)
    (mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ht.1.le))]

theorem piece_bounds (ha : 0 < A) (hx : x < A) (hy : y < A) :
    let l := piece A x - piece A y + (x-y)*(log ((A-y)/A)+1)
    0 ≤ l ∧ l ≤ (x-y)^2/(A-y) := by
  have h1 := sub_pos.mpr hx
  have h2 := sub_pos.mpr hy
  have he : piece A x - piece A y + (x-y)*(log ((A-y)/A)+1) =
      (A-x)*log ((A-x)/(A-y))+(x-y) := by
    rw [piece,piece,log_div h1.ne' ha.ne',log_div h2.ne' ha.ne',log_div h1.ne' h2.ne']
    ring
  dsimp only
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h2 h1)) h1.le
  rw [show log ((A-y)/(A-x)) = -log ((A-x)/(A-y)) by rw [←log_inv,inv_div],mul_sub,mul_one,mul_div_cancel₀ _ h1.ne'] at hh
  refine ⟨by linarith,?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos h1 h2)) h1.le) le_rfl).trans_eq ?_
  field_simp;ring

theorem boundary_bound (hm : 0 < M) (hn : M ≤ N) (hx : x < M) (hy : y < M) :
    boundary M N x ≤ boundary M N y + b M N y * (x-y) + (x-y)^2/(M-y) := by
  rw [boundary,boundary,b_eq hm hn hy]
  linarith only [(piece_bounds hm hx hy).2,
    (piece_bounds (hm.trans_le hn) (hx.trans_le hn) (hy.trans_le hn)).1]


end Noise

end ManovaMoments
