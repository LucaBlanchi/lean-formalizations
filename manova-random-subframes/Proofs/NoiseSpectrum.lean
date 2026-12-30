module

public import Proofs.NoiseMaclaurin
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

open Polynomial

def characteristic (G : Mat ι) := det (1 + (X : ℂ[X]) • G.map C)

theorem cycle (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    characteristic (A*B) = characteristic (B*A) := by
  rw [characteristic,characteristic,Matrix.map_mul,Matrix.map_mul,←Matrix.smul_mul,
    det_one_add_mul_comm,Matrix.mul_smul]

theorem sum_minors (G : Matrix κ ι ℂ) (j : ℕ) :
    (∑ T ∈ layer ι j, minor G T) = ∑ T ∈ layer κ j, elementary (lambdas G) T := by
  let h := (posSemidef_self_mul_conjTranspose G).isHermitian
  let U := h.eigenvectorUnitary
  let D := diagonal (fun i => (lambdas G i : ℂ))
  have hu : star (U:Mat κ) * U = 1 := U.2.1
  have he : G*Gᴴ = (U:Mat κ) * D * star (U:Mat κ) := h.spectral_theorem
  have hc : characteristic (Gᴴ*G) = characteristic D := by
    rw [cycle,he,cycle,←Matrix.mul_assoc,hu,Matrix.one_mul]
  have hs := congrArg (fun p : ℂ[X] => (p.coeff j).re) hc
  dsimp only [characteristic] at hs
  rw [coeff_det_one_add_X_smul_eq_sum_minors,coeff_det_one_add_X_smul_eq_sum_minors,
    Complex.re_sum,Complex.re_sum] at hs
  refine hs.trans (sum_congr rfl fun T _ => ?_)
  rw [submatrix_diagonal _ _ Subtype.val_injective,det_diagonal]
  change (∏ i : T, (lambdas G i.val:ℂ)).re = _
  rw [←Complex.ofReal_prod,Complex.ofReal_re,elementary,
    Finset.prod_subtype T (p:=fun x => x ∈ T) (fun _ => Iff.rfl)]

def ideal (m n j : ℕ) : ℝ := m.choose j * ((n:ℝ)/m)^j / n.choose j

theorem upper_volume [Nonempty κ] (hG : rt (Fᴴ*F) = Fintype.card ι)
    (hj : j ≤ Fintype.card κ) : ave (minor F) j ≤ ideal (Fintype.card κ) (Fintype.card ι) j := by
  have hx (i : κ) : 0 ≤ lambdas F i := (posSemidef_self_mul_conjTranspose F).eigenvalues_nonneg i
  have hs := symmetric_upper hx hj
  rw [ave,spectrum_sum,hG,div_le_iff₀' (layer_pos hj),layer,card_powersetCard,card_univ] at hs
  rw [ave,sum_minors,layer,layer,card_powersetCard,card_univ]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

theorem ideal_pos (hm : 0 < m) (hn : m ≤ n) (hj : j ≤ m) : 0 < ideal m n j := by
  have hp := hm.trans_le hn
  have h1 := Nat.choose_pos hj
  have h2 := Nat.choose_pos (hj.trans hn)
  unfold ideal
  positivity

theorem choose_step (hj : j ≤ m) : ((m.choose (j+1)):ℝ) = m.choose j * ((m:ℝ)-j)/(j+1) := by
  rw [eq_div_iff (by positivity),←Nat.cast_sub hj]
  exact_mod_cast Nat.choose_succ_right_eq m j

theorem ideal_step (hj : j < m) (hn : m ≤ n) :
    log (ideal m n (j+1)) = log (ideal m n j) - b m n j := by
  have hm := Nat.zero_lt_of_lt hj
  have hp := hm.trans_le hn
  have h1 := sub_pos.mpr (show (j:ℝ)<m by exact_mod_cast hj)
  have h2 := sub_pos.mpr (show (j:ℝ)<n by exact_mod_cast hj.trans_le hn)
  have hc := Nat.choose_pos (hj.le.trans hn)
  have hi := ideal_pos hm hn hj.le
  rw [b,←log_div hi.ne' (by positivity)]
  congr 1
  rw [ideal,ideal,choose_step hj.le,choose_step (hj.le.trans hn),pow_succ]
  field_simp

theorem ideal_floor (hf : Regular F k) (hm : k ≤ Fintype.card κ)
    (hn : Fintype.card κ ≤ Fintype.card ι) (hj : j ≤ k) :
    log (ideal (Fintype.card κ) (Fintype.card ι) j) - j*excess F k ≤ ave (volume F) j := by
  induction j with
  | zero => simp [ideal,empty]
  | succ j ih =>
    have he := steps hf hm hn hj
    rw [L] at he
    rw [ideal_step (show j < Fintype.card κ by omega) hn,Nat.cast_succ]
    linarith only [he,ih (by omega)]

end Noise

end ManovaMoments
