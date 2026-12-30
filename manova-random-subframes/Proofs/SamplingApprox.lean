module

public import Proofs.SamplingPolygon
public import Proofs.SamplingTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

theorem stable_approx (hc : ContinuousOn f (Set.Ici 0))
    (hf : ∀ x, 0 ≤ x → |f x| ≤ K) (he : 0 < ε) :
    ∃ g, Stable g ∧ ∀ x : ℝ, 0 ≤ x → |g x-f x| ≤ ε*(1+x) := by
  have hk := (abs_nonneg _).trans (hf 0 le_rfl)
  let L := 1+2*K/ε
  have hl : 0<L := by unfold L; positivity
  obtain ⟨g,hg,h⟩ := polygon hc hl he
  refine ⟨g,hg,fun x hx => ?_⟩
  have hh := h x hx
  rcases le_total x L with h'|h'
  · rw [min_eq_left h'] at hh
    exact hh.trans (le_mul_of_one_le_right he.le (by linarith))
  rw [min_eq_right h'] at hh
  have hL : 2*K ≤ x*ε :=
    (div_le_iff₀ he).mp ((le_add_of_nonneg_left zero_le_one).trans h')
  have ht := (abs_sub (f L) (f x)).trans (add_le_add (hf _ hl.le) (hf _ hx))
  linarith [abs_sub_le (g x) (f L) (f x)]

omit [DecidableEq κ] in
theorem sample_energy (F : Matrix κ ι ℂ) (b : Bits ι) :
    rt (subgram F b) ≤ rt (Fᴴ*F) := by
  have hh : PosSemidef (1-mask 0 b) := by
    rw [mask,←diagonal_one,diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    cases b i <;> simp [bit]
  have hu := trace_pos_mul (posSemidef_conjTranspose_mul_self F) hh
  rw [Matrix.mul_sub,Matrix.mul_one,rt_sub] at hu
  rw [subgram_factor,mask_star,rt,trace_mul_cycle,mask_idem,trace_mul_comm]
  exact sub_nonneg.mp hu

omit [DecidableEq κ] in
theorem sample_error (F : Matrix κ ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι)
    (b : Bits ι) (hε : 0 < ε) (hh : ∀ x, 0 ≤ x → |g x-f x| ≤ ε*(1+x)) :
    |sampleTest F g b-sampleTest F f b| ≤ Fintype.card ι*(2*ε) := by
  have ht := sample_energy F b
  rw [he] at ht
  have hv : test (subgram_psd F b) id ≤ Fintype.card ι := by
    rw [←spec_rt,spec_id];exact ht
  rw [sampleTest,sampleTest,test,test,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (s:=univ) (fun i _ =>
    hh _ ((subgram_psd F b).eigenvalues_nonneg i))).trans
  rw [←Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold test id at hv
  nlinarith

end Sampling

end ManovaMoments
