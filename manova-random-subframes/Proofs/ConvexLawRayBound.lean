module

public import Proofs.ConvexLawRay
public import Proofs.ConvexLawCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z H : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

variable [Nonempty κ] {V : Matrix κ ι ℂ}

theorem sample_norm (hv : V*Vᴴ=1) (b : Bits ι) : ‖V*mask 0 b‖ ≤ 1 :=
  (l2_opNorm_mul ..).trans (by rw [rows_norm _ hv,one_mul]; exact mask_bound ⟨le_rfl,zero_le_one⟩ _)

theorem direction_norm (hv : V*Vᴴ=1) (b : Bits ι) (d : κ → ℝ)
    (hd : ∀ i, |d i| ≤ K) : ‖direction V d b‖ ≤ K := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  have hn := (abs_nonneg _).trans (hd i)
  unfold direction sandwich D
  refine (l2_opNorm_mul ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (sample_norm hv b)).trans
    ((l2_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (by rw [l2_opNorm_conjTranspose];exact sample_norm hv b)).trans ?_)))
  rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hn]
  simpa using hd

theorem base_bound [Nonempty ι] (hv : V*Vᴴ=1) (hg : 0 < γ) (b : Bits ι) (i : ι) :
    (subgram_psd (base γ V) b).isHermitian.eigenvalues i ≤ γ⁻¹ := by
  apply (eigen_norm (subgram_psd _ _) i).trans
  rw [subgram_eq _ _ _ (base_gram _ hg)]
  exact direction_norm hv _ _ (fun j => (abs_of_pos (by positivity : 0 < γ⁻¹)).le)

def low (L : ℝ) (u : κ → ℝ) (i : κ) := min (u i) L
def fraction (L : ℝ) (u : κ → ℝ) (n : ℕ) := (∑ i, low L u i)/(n:ℝ)
def drift (L γ : ℝ) (u : κ → ℝ) (n : ℕ) (i : κ) :=
  low L u i - fraction L u n * γ⁻¹

variable {u : κ → ℝ} {n : ℕ}

omit [Nonempty κ] [DecidableEq κ] in
theorem fraction_range (hu : ∀ i, 0 ≤ u i) (hL : 0 ≤ L) (hs : ∑ i, u i = n)
    (hn : (0:ℝ)<n) : fraction L u n ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => le_min (hu i) hL) hn.le,?_⟩
  rw [fraction,div_le_iff₀ hn,one_mul,←hs]
  exact sum_le_sum fun i _ => min_le_left _ _

omit [Nonempty κ] [DecidableEq κ] in
theorem drift_bound (hg : 0 < γ) (hu : ∀ i, 0 ≤ u i) (hL : 0 ≤ L)
    (hs : ∑ i, u i = n) (hn : (0:ℝ)<n) (i : κ) :
    |drift L γ u n i| ≤ L + γ⁻¹ := by
  have hf := fraction_range hu hL hs hn
  have hp := inv_pos.mpr hg
  have hd : 0 ≤ low L u i := le_min (hu i) hL
  have he : low L u i ≤ L := min_le_right _ _
  rw [drift,abs_le]
  constructor <;> nlinarith [hf.1,hf.2]

omit [Nonempty κ] [DecidableEq κ] in
theorem drift_sum (hg : 0 < γ) (u : κ → ℝ) (hn : (0:ℝ)<n)
    (hγ : (Fintype.card κ:ℝ) = γ*n) (L : ℝ) : ∑ i, drift L γ u n i = 0 := by
  simp only [drift,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hγ,fraction]
  field_simp
  ring

end ConvexLaw

end ManovaMoments
