module
public import Proofs.Raj.Waves

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {K : Set Torus} {L : AddSubgroup Torus} {q r n : ℕ}
    {u : Word → Lp ℂ 2 (chaos ρ q)}

variable {τ : Measure Torus}

lemma times_mem (n : ℤ) (f : Lp ℂ 2 τ) :
    MemLp (fun x => fourier n x * f x) 2 τ :=
  (Lp.memLp f).of_le (by fun_prop) (ae_of_all _ <| fun x => by rw [norm_mul,normF,one_mul])

def mult (n : ℤ) (f : Lp ℂ 2 τ) := (times_mem n f).toLp _

lemma mul_ae (n : ℤ) (f : Lp ℂ 2 τ) : ∀ᵐ x ∂τ, mult n f x = fourier n x * f x :=
  (times_mem n f).coeFn_toLp

def multiplier (n : ℤ) (τ : Measure Torus) : Lp ℂ 2 τ →ₗᵢ[ℂ] Lp ℂ 2 τ where
  toFun := mult n
  map_add' f g := by
    apply Lp.ext
    filter_upwards [mul_ae n f,mul_ae n g,mul_ae n (f+g),Lp.coeFn_add f g,
      Lp.coeFn_add (mult n f) (mult n g)] with x hf hg hs ht ht'
    rw [ht',hs,ht,Pi.add_apply,Pi.add_apply,hf,hg,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mul_ae n f,mul_ae n (c • f),Lp.coeFn_smul c f,
      Lp.coeFn_smul c (mult n f)] with x hf hg hs ht
    simp only [RingHom.id_apply,ht,hg,hs,Pi.smul_apply,hf,mul_smul_comm]
  norm_map' f := by
    have H : ∀ᵐ x ∂τ, ‖mult n f x‖ = ‖f x‖ := by
      filter_upwards [mul_ae n f] with x hx
      rw [hx,norm_mul,normF,one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (H.mono fun _ hx => hx.le))
      (Lp.norm_le_norm_of_ae_le (H.mono fun _ hx => hx.ge))

lemma series_eff (hu : Realizes ρ q u) (n : ℤ) (a : Word) :
    u (moved (n*q) a) = multiplier n (chaos ρ q) (u a) := by
  apply Lp.ext
  apply lift_ae (P:=fun t => u (moved (n*q) a) t = multiplier n (chaos ρ q) (u a) t)
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  intro k
  filter_upwards [hu (moved (n*q) a) k,hu a k,hu (letter (n*q)) k,
    pull (P:=fun t => mult n (u a) t = fourier n t * u a t) (mul_ae n (u a)) k,
    pull (P:=fun t => ContinuousMap.toLp 2 (chaos ρ q) ℂ (fourier n) t = fourier n t)
      (ContinuousMap.coeFn_toLp _ _) k] with z hz hz' hf hm hp
  change _ = mult n (u a) _
  rw [hm,hz,hz',← hp,← series_letters hu n,hf]
  simp only [moved_poly,poly,prod_mul_distrib]

end SpectralMultiplicity.Raj
