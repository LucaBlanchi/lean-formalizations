module

public import Proofs.BiasPairs
public import Proofs.Decondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def layerMean (k : ℕ) (f : Bits ι → ℂ) :=
  (∑ S ∈ layer ι k, f (bitsOf S)) / ((layer ι k).card:ℂ)

def avg (m : Option ℕ) (p : ℝ) (f : Bits ι → ℂ) :=
  match m with
  | none => mean p f
  | some k => layerMean k f

def admissible (n : ℕ) (p : ℝ) (m : Option ℕ) := ∀ k, m=some k → (n:ℝ)*p=k

def fixedTerm (m : Option ℕ) : ℝ := if m.isSome then 1 else 0

def signalBias (m : Option ℕ) (P : Mat ι) (γ p t : ℝ) (z : ℂ) :=
  avg m p (response P γ p (t*z))

namespace Regular
variable (h : Regular P γ p z C)
include h
local notation "T" => core P γ p z

theorem controlled (hp : Density p) (φ : ℂ → ℝ) (hφ : ∀ x y, φ (x-y) = φ x-φ y)
    (hu : ∀ x, |φ x| ≤ ‖x‖) :
    Controlled (fun _ => layerRate C) (fun S => φ (response P γ p z (bitsOf S))) := by
  let f (S : Finset ι) := φ (response P γ p z (bitsOf S))
  have hd (S : Finset ι) (i : ι) (hi : i ∈ S) : loss f S i = φ (charge T p (bitsOf S) i) := by
    rw [loss,←h.erase (bits_mem hi),hφ,←erase_bits]
  have hc := h.pos
  have hr := pairRate_pos hc.le
  constructor
  · intro S i hi
    change |loss f S i| ≤ _
    rw [hd S i hi]
    exact ((hu _).trans (h.charge_bound hp ..)).trans (le_add_of_nonneg_right (by positivity))
  intro S
  refine le_trans ?_ (le_mul_of_one_le_left
    (sum_nonneg (fun _ _ => layerRate_pos hc.le)) (by norm_num : (1:ℝ) ≤ 6))
  refine sum_le_sum fun j hj => ?_
  let d := pairSize (T (bitsOf S)) (middle T p (bitsOf S))
  calc
    _ ≤ ∑ i ∈ S.erase j, pairRate C*d i j := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      change |loss f (S.erase j) i - loss f S i| ≤ _
      rw [hd _ i hi,hd _ i hi',erase_bits,←hφ]
      exact (hu _).trans (h.charge_pair hp (bits_mem hi') (bits_mem hj) hne)
    _ ≤ ∑ i, pairRate C*d i j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
      unfold d pairSize;positivity
    _ ≤ layerRate C := by
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (pair_sum _ _ j (h.bound _) (h.mid_norm hp _)) hr).trans
        (le_add_of_nonneg_left (by unfold singleRate;positivity))

theorem fixed [Nonempty ι] (hp : 0 < p) (hq : p < 1) {k : ℕ} (hk : (Fintype.card ι:ℝ)*p=k) :
    ‖mean p (response P γ p z) - layerMean k (response P γ p z)‖ ≤ 48 * layerRate C := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by rw [←hk];positivity)
  have hk1 : k < Fintype.card ι := by
    exact_mod_cast (show (k:ℝ) < Fintype.card ι by rw [←hk];exact mul_lt_of_lt_one_right hn hq)
  have hh (φ : ℂ → ℝ) (hφ : ∀ x y, φ (x-y) = φ x-φ y) (hu : ∀ x, |φ x| ≤ ‖x‖) :
      |E p (fun b => φ (response P γ p z b)) -
        ave (fun S => φ (response P γ p z (bitsOf S))) k| ≤ 24*layerRate C := by
    have hg : Density p := ⟨hp.le,hq.le⟩
    have he := (h.controlled hg φ hφ hu).fixed (fun _ => layerRate_pos h.pos.le) hk1 hk0 hg hk
    simpa only [show ∀ b : Bits ι, bitsOf (support b) = b from (subsets ι).left_inv,
      sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hn.ne'] using he
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,show 48 * layerRate C = 24*layerRate C+24*layerRate C by ring]
  apply add_le_add
  · simpa only [E,ave,mean,layerMean,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      ←Complex.ofReal_natCast,Complex.div_ofReal_re] using hh Complex.re Complex.sub_re Complex.abs_re_le_norm
  simpa only [E,ave,mean,layerMean,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    ←Complex.ofReal_natCast,Complex.div_ofReal_im] using hh Complex.im Complex.sub_im Complex.abs_im_le_norm

end Regular

theorem Box.both [Nonempty ι] (h : Box a γ p t) (hf : Flat γ P) (hz : z ∈ tube a)
    {m : Option ℕ} (hm : admissible (Fintype.card ι) p m) :
    ‖signalBias m P γ p t z‖ ≤ allowance a * energy (off γ P) + 48*layerRate (ceiling a) := by
  have hu := h.terminal hf hz
  have hl := h.independent hf hz
  cases m with
  | none => exact hl.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (layerRate_pos hu.pos.le)))
  | some k =>
    have hh := hu.fixed h.prob h.q (hm k rfl)
    rw [norm_sub_rev] at hh
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh hl).trans_eq (add_comm ..))

end Bias

end ManovaMoments
