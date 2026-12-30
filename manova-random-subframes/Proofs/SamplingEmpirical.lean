module

public import Proofs.SamplingApprox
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

def empirical (F : Matrix κ ι ℂ) (f : ℝ → ℝ) (b : Bits ι) :=
  (sampleTest F f b - (Fintype.card ι - pop b)*f 0)/pop b

def center (F : Matrix κ ι ℂ) (g : ℝ → ℝ) (u a : ℝ) (b : Bits ι) :=
  sampleTest F g b - Fintype.card ι * u + pop b * (u-a)

omit [DecidableEq κ] in
theorem center_bound (F : Matrix κ ι ℂ) {a u : ℝ}
    (hg : LipschitzBits K (sampleTest F g)) : LipschitzBits (K+|u-a|) (center F g u a) := by
  intro b i
  rw [center,center,add_sub_add_comm,sub_sub_sub_cancel_right,←sub_mul,jump_pop,one_mul]
  exact (abs_add_le ..).trans (add_le_add (hg b i) le_rfl)

omit [DecidableEq κ] in
theorem center_mean (p : ℝ) (F : Matrix κ ι ℂ) (g : ℝ → ℝ) (u a : ℝ) :
    E p (center F g u a) = E p (sampleTest F g) - Fintype.card ι * u +
      (u-a)*(Fintype.card ι * p) := by
  unfold center
  simp_rw [mul_comm (pop _)]
  rw [E_add,E_sub,E_const,E_mul,E_pop]

omit [DecidableEq κ] in
theorem center_error (hp : Density p)
    (F : Matrix κ ι ℂ) (he : rt (Fᴴ*F) = Fintype.card ι)
    (hε : 0 < ε) (hh : ∀ x, 0 ≤ x → |g x-f x| ≤ ε*(1+x)) :
    |E p (sampleTest F g)-E p (sampleTest F f)| ≤ Fintype.card ι*(2*ε) := by
  have hh' b := sample_error F he b hε hh
  have h1 := E_mono hp (f:=fun _ => -(Fintype.card ι*(2*ε)))
    (g:=fun b => sampleTest F g b-sampleTest F f b) (fun b => (abs_le.mp (hh' b)).1)
  have h2 := E_mono hp (g:=fun _ => Fintype.card ι*(2*ε))
    (f:=fun b => sampleTest F g b-sampleTest F f b) (fun b => (abs_le.mp (hh' b)).2)
  rw [E_const,E_sub] at h1 h2
  exact abs_le.mpr ⟨h1,h2⟩

omit [DecidableEq κ] in
theorem deviation (F : Matrix κ ι ℂ) (b : Bits ι) {a : ℝ} (hb : 0 < pop b)
    (h : ε ≤ |empirical F f b - a|) :
    ε * pop b ≤ |center F f (f 0) a b| := by
  apply (mul_le_mul_of_nonneg_right h hb.le).trans_eq
  rw [←abs_of_pos hb,←abs_mul,sub_mul,empirical,div_mul_cancel₀ _ hb.ne',center]
  congr 1
  ring

end Sampling

end ManovaMoments
