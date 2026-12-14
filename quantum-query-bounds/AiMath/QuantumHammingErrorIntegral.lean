module

public import AiMath.QuantumHammingErrorPotential

@[expose] public section

set_option maxHeartbeats 800000
namespace AiMath.Quantum.Hamming
noncomputable section

private theorem mixed_sqrt_bounds {d ell : ℝ} (hd : 0 ≤ d) (hell : 0 ≤ ell) :
    d*Real.sqrt d*Real.sqrt ell ≤ d^2+ell^2 ∧
      2*Real.sqrt d*Real.sqrt ell ≤ d+ell := by
  let u := Real.sqrt d
  let v := Real.sqrt ell
  have hu : 0 ≤ u := Real.sqrt_nonneg d
  have hv : 0 ≤ v := Real.sqrt_nonneg ell
  have husq : u^2=d := Real.sq_sqrt hd
  have hvsq : v^2=ell := Real.sq_sqrt hell
  have hu4 : u^4=d^2 := by calc
    _ = (u^2)^2 := by ring
    _ = _ := by rw [husq]
  have hv4 : v^4=ell^2 := by calc
    _ = (v^2)^2 := by ring
    _ = _ := by rw [hvsq]
  have hp := mul_nonneg (sq_nonneg (u-v))
    (show 0 ≤ 3*u^2+2*u*v+v^2 by positivity)
  have heq : d*u*v=u^3*v := by rw [← husq]; ring
  constructor
  · change d*u*v ≤ d^2+ell^2
    rw [heq]
    nlinarith [sq_nonneg d,sq_nonneg ell]
  · change 2*u*v ≤ d+ell
    nlinarith [sq_nonneg (u-v)]

private theorem inverse_clearance_bound {ell d a : ℝ}
    (hell : 0 < ell) (hd : 0 ≤ d) (ha : 0 < a)
    (hclear : ell^2/(d+ell) ≤ a) :
    1/a ≤ (d+ell)/ell^2 ∧
      1/Real.sqrt a ≤ (Real.sqrt d+Real.sqrt ell)/ell := by
  have hden : 0 < d+ell := by positivity
  have hprod := (div_le_iff₀ hden).1 hclear
  have hi : 1/a ≤ (d+ell)/ell^2 := by
    apply (div_le_div_iff₀ ha (sq_pos_of_pos hell)).2
    simpa only [one_mul,mul_one,mul_comm] using hprod
  have hroots : d+ell ≤ (Real.sqrt d+Real.sqrt ell)^2 := by
    nlinarith [Real.sq_sqrt hd,Real.sq_sqrt hell.le,
      mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg ell)]
  have hratio := div_le_div_of_nonneg_right hroots (sq_nonneg ell)
  have hsq : (1/Real.sqrt a)^2 ≤ ((Real.sqrt d+Real.sqrt ell)/ell)^2 := by
    rw [div_pow,one_pow,Real.sq_sqrt ha.le,div_pow]
    exact hi.trans hratio
  exact ⟨hi,(sq_le_sq₀ (by positivity) (by positivity)).1 hsq⟩

private theorem inverse_sqrt_error_term {ell d a : ℝ}
    (hell : 0 < ell) (hd : 0 ≤ d) (ha : 0 < a)
    (hclear : ell^2/(d+ell) ≤ a) :
    2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell)/Real.sqrt a ≤
      4*d^2/ell^4+3*d/ell^2+1/ell+2/ell^2 := by
  have hc := (inverse_clearance_bound hell hd ha hclear).2
  have hmix := mixed_sqrt_bounds hd hell.le
  have hmix2 := mul_le_mul_of_nonneg_right hmix.2 (sq_nonneg ell)
  have hcoeff : 0 ≤ 2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell) := by positivity
  calc
    _ = 2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell)*(1/Real.sqrt a) := by ring
    _ ≤ 2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell)*
        ((Real.sqrt d+Real.sqrt ell)/ell) := mul_le_mul_of_nonneg_left hc hcoeff
    _ ≤ _ := by
      apply (mul_le_mul_iff_left₀ (pow_pos hell 4)).1
      have heqL : (2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell)*
          ((Real.sqrt d+Real.sqrt ell)/ell))*ell^4 =
          2*d^2+2*d*Real.sqrt d*Real.sqrt ell+
            2*d*ell^2+2*Real.sqrt d*Real.sqrt ell*ell^2 := by
        have hs := Real.sq_sqrt hd
        field_simp [hell.ne']
        linear_combination (d+ell^2)*hs
      have heqR : (4*d^2/ell^4+3*d/ell^2+1/ell+2/ell^2)*ell^4 =
          4*d^2+3*d*ell^2+ell^3+2*ell^2 := by field_simp [hell.ne'] <;> ring
      rw [heqL,heqR]
      nlinarith only [hmix.1,hmix2]

/-- The complete continuous envelope integral has the required five-term
bound. The lower clearance and upper radius are explicit geometric
conditions, not assumptions on the accumulated walk error. -/
theorem integral_uniformErrorEnvelope_bound {ell d a b n : ℝ}
    (hell : 1 ≤ ell) (hd : 0 ≤ d) (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    (hclear : ell^2/(d+ell) ≤ a) :
    (∫ δ in a..b, uniformErrorEnvelope ell d δ) ≤
      n/ell^3+Real.log n/ell+4*d^2/ell^4+4*d/ell^2+4/ell := by
  have hellpos : 0 < ell := by linarith
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := hapos.trans_le hab
  have hnpos : 0 < n := hbpos.trans_le hbn
  have hA : 0 ≤ d*Real.sqrt d/ell^3+Real.sqrt d/ell := by positivity
  have haTerm : 0 ≤ a/ell^3 := by positivity
  have hbTerm : 0 ≤ 2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell)/Real.sqrt b := by positivity
  have hbInv : 0 ≤ 1/b := by positivity
  have hlogA : 0 ≤ Real.log a/ell := div_nonneg (Real.log_nonneg ha) hellpos.le
  have hlogBN := div_le_div_of_nonneg_right
    ((Real.log_le_log_iff hbpos hnpos).2 hbn) hellpos.le
  have hbScale := div_le_div_of_nonneg_right hbn (show 0 ≤ ell^3 by positivity)
  have hi := (inverse_clearance_bound hellpos hd hapos hclear).1
  have hterm := inverse_sqrt_error_term hellpos hd hapos hclear
  have hinv : 1/a ≤ d/ell^2+1/ell := by
    convert hi using 1 <;> field_simp [hellpos.ne'] <;> ring
  have hsquare : ell ≤ ell^2 := by nlinarith
  have hsmall : 1/ell^2 ≤ 1/ell :=
    div_le_div_of_nonneg_left (by norm_num) hellpos hsquare
  rw [integral_uniformErrorEnvelope hellpos hapos hab]
  calc
    _ ≤ b/ell^3+2*(d*Real.sqrt d/ell^3+Real.sqrt d/ell)/Real.sqrt a+
        Real.log n/ell+1/a := by
      dsimp [uniformErrorPotential]
      nlinarith only [haTerm,hbTerm,hbInv,hlogA,hlogBN]
    _ ≤ _ := by
      ring_nf at hbScale hterm hinv hsmall ⊢
      nlinarith only [hbScale,hterm,hinv,hsmall]

#print axioms integral_uniformErrorEnvelope_bound
end
end AiMath.Quantum.Hamming
