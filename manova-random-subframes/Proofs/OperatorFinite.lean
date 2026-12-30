module

public import Proofs.OperatorLinear
public import Proofs.OperatorApprox
public import Proofs.ConvexLawKernelLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Operator
open Filter Topology
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {A B D W : Matrix ι ι ℝ} {x y : ι → ℝ} {t s a d : ℝ} {f : ℝ → ℝ}
open ConvexLaw
variable {γ p ρ ε : ℝ} {m : Option ℕ} {g : ℝ → ℝ}

variable [Nonempty ι] [Nonempty J] (F : Matrix J ι ℂ)
  (hi : Interior γ p) (hγ : (Fintype.card J:ℝ) = γ*Fintype.card ι)
  (he : rt (Fᴴ*F) = Fintype.card ι)
include hi hγ he

theorem bernoulli_kernel (hr : 0 < ρ) :
    reference γ p (ConvexLaw.kernel ρ) ≤ obs p none F (ConvexLaw.kernel ρ) := by
  obtain ⟨e,hb,_⟩ := benchmark_exists hi.hg hi.hp hi.hq hr
  rw [ref_kernel hi hr hb,independent F hi.hp hr.le]
  have hh := mmse _ hi.hp hi.hq hi.hg hr hγ (scaled_energy F _ hr.le he) hb
  linarith only [mul_le_mul_of_nonneg_left hh hi.hp.le]

theorem bernoulli_simple (hf : Simple f) :
    reference γ p f ≤ obs p none F f := by
  have hv : Valid (Fintype.card ι) p none := ⟨hi.hp,hi.hq,fun _ h => by contradiction⟩
  induction hf with
  | affine a b => rw [obs_affine hv F he,ref_affine hi]
  | @kernel c ρ hc hr =>
    rw [(ref_form hi le_rfl).mul,obs_mul]
    exact mul_le_mul_of_nonneg_left (bernoulli_kernel F hi hγ he hr) hc
  | add h1 h2 ha hb =>
    rw [ref_add hi h1.cont h2.cont,obs_add];exact add_le_add ha hb
  | congr _ h h1 => rwa [←ref_eq hi h,←obs_congr p none F h]

theorem bernoulli (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0)) (hf : Midpoint f) :
    sigmaLaw γ p (fun x => f (x/γ)) ≤ active p none F f := by
  have hv : Valid (Fintype.card ι) p none := ⟨hi.hp,hi.hq,fun _ h => by contradiction⟩
  have hh : reference γ p f ≤ obs p none F f := by
    refine le_of_forall_pos_le_add fun ε heps => ?_
    obtain ⟨g,hg,hgf,hh⟩ := hf.approx hc (inv_nonneg.mpr hi.hg.le) heps
    exact sub_le_iff_le_add.mp ((ref_lower hi hc hg hh).trans
      ((bernoulli_simple F hi hγ he hg).trans (obs_mono hv F hgf)))
  rw [active,le_div_iff₀ hi.hp]
  rw [reference] at hh
  linarith

end Operator

end ManovaMoments
