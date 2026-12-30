module

public import Proofs.SamplingFlip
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

def Stable (f : ℝ → ℝ) :=
  ∃ K : ℝ, 0<K ∧ ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
    (F : Matrix J I ℂ), LipschitzBits K (sampleTest F f)

theorem constant (c : ℝ) : Stable (fun _ => c) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro I J _ _ _ F b i
  simp [sampleTest,test]

theorem stable_hinge {v : ℝ} (hv : 0 ≤ v) : Stable (hinge v) :=
  ⟨v+1,by positivity,fun _ _ _ _ _ F => hinge_jump F hv⟩

theorem Stable.add (hf : Stable f) (hg : Stable g) :
    Stable (fun x => f x+g x) := by
  obtain ⟨K,hK,he⟩ := hf
  obtain ⟨L,hL,hl⟩ := hg
  refine ⟨K+L,add_pos hK hL,?_⟩
  intro I J _ _ _ F b i
  have hh (u : Bits I) : sampleTest F (fun x => f x+g x) u = sampleTest F f u + sampleTest F g u :=
    sum_add_distrib
  rw [hh,hh,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (he I J F b i) (hl I J F b i))

theorem Stable.scale (hf : Stable f) (c : ℝ) :
    Stable (fun x => c*f x) := by
  obtain ⟨K,hK,he⟩ := hf
  refine ⟨1+|c| * K,by positivity,?_⟩
  intro I J _ _ _ F b i
  have hh (u : Bits I) : sampleTest F (fun x => c*f x) u = c * sampleTest F f u :=
    (Finset.mul_sum ..).symm
  rw [hh,hh,←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (he I J F b i) (abs_nonneg _)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem Stable.sub (hf : Stable f) (hg : Stable g) :
    Stable (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

def ramp (a d x : ℝ) := d - hinge (a+d) x + hinge a x

theorem stable_ramp {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) : Stable (ramp a d) :=
  ((constant d).sub (stable_hinge (add_nonneg ha hd.le))).add (stable_hinge ha)

theorem ramp_zero {a d x : ℝ} (hd : 0 < d) (hx : x ≤ a) : ramp a d x = 0 := by
  rw [ramp,hinge,hinge,max_eq_left (by linarith : 0 ≤ a+d-x),max_eq_left (sub_nonneg.mpr hx)]
  ring

theorem ramp_end {a d x : ℝ} (hd : 0 < d) (hx : a+d ≤ x) : ramp a d x = d := by
  rw [ramp,hinge,hinge,max_eq_right (sub_nonpos.mpr hx),max_eq_right (by linarith : a-x ≤ 0)]
  ring

end Sampling

end ManovaMoments
