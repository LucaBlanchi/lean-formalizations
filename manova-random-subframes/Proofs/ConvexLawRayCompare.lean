module

public import Proofs.ConvexLawRayBound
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

variable [Nonempty ι] [Nonempty κ] {V F : Matrix κ ι ℂ}

def score (γ : ℝ) (V : Matrix κ ι ℂ) (d : κ → ℝ) (h : ℝ → ℝ) (b : Bits ι) :=
  rt (spec (subgram_psd (base γ V) b) h * direction V d b)

def sampleTest (F : Matrix κ ι ℂ) (f : ℝ → ℝ) (b : Bits ι) := test (subgram_psd F b) f

theorem sample_compare (hv : V*Vᴴ=1) (hg : 0 < γ) (hm : γ⁻¹ ≤ M)
    (u : κ → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = Fintype.card ι)
    (hf : Fᴴ*F = sandwich V u) (hL : 0 < L)
    (hh : Support f h M ε K) (b : Bits ι) :
    sampleTest (base γ V) f b - score γ V (drift L γ u (Fintype.card ι)) h b ≤
      sampleTest F f b + Fintype.card ι*ε +
        ((M+2)*K+1) * ((Fintype.card ι:ℝ)/L) := by
  let c := low L u
  let r := fun i => u i-c i
  let a := fraction L u (Fintype.card ι)
  let d := drift L γ u (Fintype.card ι)
  let X := D (fun i => Real.sqrt (r i)) * (V*mask 0 b)
  have hc : ∀ i, 0 ≤ c i := fun i => le_min (hu i) hL.le
  have hr : ∀ i, 0 ≤ r i := fun i => sub_nonneg.mpr (min_le_left _ _)
  have he : subgram F b - Xᴴ*X = sandwich (V*mask 0 b) c := by
    have he' : Xᴴ*X = sandwich (V*mask 0 b) r := sandwich_root _ _ hr
    rw [subgram_eq _ _ _ hf,he',direction,sandwich,sandwich,sandwich,←Matrix.sub_mul,
      ←Matrix.mul_sub,D,D,D,diagonal_sub]
    simp only [r,Complex.ofReal_sub,sub_sub_cancel]
  have he' : subgram F b - Xᴴ*X =
      direction V d b + (a:ℂ) • subgram (base γ V) b := by
    rw [he,subgram_eq _ _ _ (base_gram _ hg), direction,direction,←sandwich_affine]
    simp only [d,drift,c,a,sub_add_cancel]
  have hx (i : κ) (hi : u i/L < 1) (j : ι) : X i j = 0 := by
    have hi' : u i < L := by simpa using (div_lt_iff₀ hL).mp hi
    simp [X,D,diagonal_mul,r,c,low,min_eq_left hi'.le]
  have ht := compare (subgram_psd (base γ V) b) (subgram_psd F b) _ X (fun i => u i/L)
    (fun i => div_nonneg (hu i) hL.le) hx he' (by rw [he];exact sandwich_psd _ _ hc)
    (fraction_range hu hL.le hs (by positivity)).2 ((inv_pos.mpr hg).le.trans hm)
    (fun i => (base_bound hv hg b i).trans hm) hh
  rw [←sum_div,hs] at ht
  exact ht

end ConvexLaw

end ManovaMoments
