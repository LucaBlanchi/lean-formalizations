module

public import Proofs.Erasure
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open scoped ComplexOrder ComplexConjugate
open Matrix Finset Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def diagSpec (M : Mat κ) (h : M.PosSemidef) (x : ℝ) :=
  diagonal (fun i => ((1+x*h.isHermitian.eigenvalues i:ℝ):ℂ))

theorem spec_translate (M : Mat κ) (h : M.PosSemidef) (x : ℝ) :
    1 + (x:ℂ) • M = Unitary.conjStarAlgAut ℂ (Mat κ) h.isHermitian.eigenvectorUnitary (diagSpec M h x) := by
  let e := h.isHermitian.eigenvalues
  have he : diagSpec M h x = 1+(x:ℂ) • diagonal (RCLike.ofReal ∘ e : κ → ℂ) := by
    unfold diagSpec
    rw [←diagonal_smul,←diagonal_one,diagonal_add]
    congr 1; funext i
    simp [e]
  rw [he,map_add,map_one,map_smul,←h.isHermitian.spectral_theorem]

theorem spec_inv (M : Mat κ) (h : M.PosSemidef) (x : ℝ) (hx : 0 ≤ x) :
    rt ((1 + (x:ℂ) • M)⁻¹) = ∑ i, (1+x*h.isHermitian.eigenvalues i)⁻¹ := by
  let d (i : κ) := 1+x*h.isHermitian.eigenvalues i
  have hd (i : κ) : d i ≠ 0 := by
    have := h.eigenvalues_nonneg i;unfold d;positivity
  let C := Unitary.conjStarAlgAut ℂ (Mat κ) h.isHermitian.eigenvectorUnitary
  let Y := diagonal (fun i => (((d i)⁻¹:ℝ):ℂ))
  have hi : diagSpec M h x * Y = 1 := by
    change diagonal (fun i => (d i:ℂ)) * Y = _
    have hz (i : κ) : (d i:ℂ)*((d i)⁻¹:ℝ)=1 := by exact_mod_cast mul_inv_cancel₀ (hd i)
    simp only [Y,diagonal_mul_diagonal,hz,diagonal_one]
  rw [spec_translate M h]
  have hc : (C (diagSpec M h x))⁻¹ = C Y := Matrix.inv_eq_right_inv (by rw [←map_mul,hi,map_one])
  rw [hc,rt]
  let U := h.isHermitian.eigenvectorUnitary
  have hu : star (U:Mat κ) * U = 1 := U.2.1
  unfold C
  rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,hu,one_mul]
  simp only [Y,d,trace_diagonal,Complex.re_sum,Complex.ofReal_re]

theorem spec_det (M : Mat κ) (h : M.PosSemidef) (x : ℝ) :
    ((1+(x:ℂ) • M).det).re = ∏ i, (1+x*h.isHermitian.eigenvalues i) := by
  let U := h.isHermitian.eigenvectorUnitary
  have hu : star (U:Mat κ) * U = 1 := U.2.1
  rw [spec_translate M h,Unitary.conjStarAlgAut_apply,det_mul,det_mul,mul_comm _ (det (star _)),←mul_assoc,
    ←det_mul,hu,det_one,one_mul,diagSpec,det_diagonal,←Complex.ofReal_prod,Complex.ofReal_re]

def signal (F : Matrix κ ι ℂ) (b : Bits ι) := (F*mask 0 b) * (F*mask 0 b)ᴴ

omit [DecidableEq κ] in
theorem signal_psd (F : Matrix κ ι ℂ) (b : Bits ι) : PosSemidef (signal F b) :=
  posSemidef_self_mul_conjTranspose _

def logPower (F : Matrix κ ι ℂ) (b : Bits ι) (x : ℝ) :=
  Real.log ((1+(x:ℂ) • signal F b).det.re)

def gain (F : Matrix κ ι ℂ) (b : Bits ι) (x : ℝ) :=
  ∑ i, (signal_psd F b).isHermitian.eigenvalues i / (1+x*(signal_psd F b).isHermitian.eigenvalues i)

theorem power_deriv (F : Matrix κ ι ℂ) (b : Bits ι) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (logPower F b) (gain F b x) x := by
  let d := (signal_psd F b).isHermitian.eigenvalues
  have hd (i : κ) : 0 < 1+x*d i := by
    have h : 0 ≤ d i := (signal_psd F b).eigenvalues_nonneg i
    positivity
  have hh (i : κ) : HasDerivAt (fun t : ℝ => 1+t*d i) (d i) x := by
    simpa using ((hasDerivAt_id' x).mul_const (d i)).const_add 1
  unfold logPower
  simp_rw [spec_det _ (signal_psd F b)]
  have he := HasDerivAt.fun_sum (u:=univ) (fun i _ => (hh i).log (hd i).ne')
  apply he.congr_of_eventuallyEq
  have hn : ∀ᶠ t : ℝ in nhds x, ∀ i, 1 + t*d i ≠ 0 :=
    eventually_all.mpr fun i => (hh i).continuousAt.eventually_ne (hd i).ne'
  filter_upwards [hn] with t ht
  exact Real.log_prod fun i _ => ht i

end ManovaMoments
