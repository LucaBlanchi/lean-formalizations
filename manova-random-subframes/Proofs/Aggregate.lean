module

public import Proofs.Singular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {p γ ρ e t k b : ℝ}

theorem aggregate (hp : 0 < p) (hq : p < 1) (B : Matrix κ ι ℂ)
    (U : Mat κ) (hu : U * Uᴴ = 1) (d : κ → ℝ)
    (hb : B*Bᴴ = rotateDiag U d) (hd : ∀ i, 0 ≤ d i)
    (y : ℝ) (hy : y < 1) (hc : cross p B B = y*Fintype.card ι)
    (hk : k = (1-p*y)/(p*(1-y))) (hk' : 0 < k)
    (ht : rt (T p B) = t*Fintype.card κ) (ht' : 0 < t)
    (he : t*(∑ i, d i) = b*Fintype.card κ)
    (hb' : 0 < b) (ha : 0 ≤ k*(1-t)) (hab : k*(1-t) ≤ b) :
    ∑ i, (Real.sqrt (t*d i)-Real.sqrt b)^2 ≤
      (penalty t k b + 4)*((b-k*(1-t))*Fintype.card κ) := by
  let x := weights U (T p B)
  let c (i : κ) := coefficient t k b (x i) (d i)
  let a := k*(1-t)
  have he' : k*p*y*Fintype.card ι = a*Fintype.card κ := by
    have hu' := self_trace B p
    rw [hc,ht] at hu'
    unfold a
    linarith [congrArg (fun z => z*k) hu']
  have ht0 : ∑ i, tangent t k (x i) = 0 := by
    simp only [tangent,←sum_div,←Finset.mul_sum,sum_sub_distrib,x,weights_sum _ _ hu,ht,
      sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card κ:ℝ) t,sub_self,mul_zero,zero_div]
  let r (i : κ) := 2*k*c i*(1-x i)-c i^2*d i*x i
  have hr : ∑ i, r i ≤ a*Fintype.card κ :=
    (rows_test hp hq B U hu d c hb y hy hc hk).trans_eq he'
  have hg (i : κ) : (Real.sqrt (t*d i)-Real.sqrt b)^2 ≤
      penalty t k b * (t*d i + r i - 2*a + tangent t k (x i)) + 4*(b-a) :=
    penalty_lower ht' hk' (weights_pos U (T_psd ⟨hp.le,hq.le⟩ B) i) (hd i) hb' ha hab
  refine (sum_le_sum (s:=univ) (fun i _ => hg i)).trans ?_
  rw [sum_add_distrib,←Finset.mul_sum,sum_add_distrib,ht0,sum_sub_distrib,
      sum_add_distrib,←Finset.mul_sum,he]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change _ ≤ (penalty t k b+4)*((b-a)*_)
  linarith [mul_le_mul_of_nonneg_left hr (penalty_pos ht' hk' hb').le]

def lambdas (F : Matrix κ ι ℂ) := (posSemidef_self_mul_conjTranspose F).isHermitian.eigenvalues

def deviation (γ : ℝ) (F : Matrix κ ι ℂ) :=
  ∑ i, (Real.sqrt (γ*lambdas F i)-1)^2

omit [DecidableEq ι] in
theorem spectrum_sum (F : Matrix κ ι ℂ) : ∑ i, lambdas F i = rt (Fᴴ*F) := by
  rw [rt,trace_mul_comm,(posSemidef_self_mul_conjTranspose F).isHermitian.trace_eq_sum_eigenvalues,
    Complex.re_sum]
  rfl

omit [DecidableEq ι] in
theorem spectrum_energy (F : Matrix κ ι ℂ) (hr : 0 < ρ) :
    ∃ U : Mat κ, U * Uᴴ = 1 ∧ (((Real.sqrt ρ:ℝ):ℂ) • F) * (((Real.sqrt ρ:ℝ):ℂ) • F)ᴴ =
      rotateDiag U (fun i => ρ*lambdas F i) := by
  let h := (posSemidef_self_mul_conjTranspose F).isHermitian
  let U := h.eigenvectorUnitary
  have hu : (U:Mat κ) * (U:Mat κ)ᴴ = 1 := U.2.2
  refine ⟨U,hu,?_⟩
  have he : ((Real.sqrt ρ:ℝ):ℂ)*((Real.sqrt ρ:ℝ):ℂ) = ρ := by exact_mod_cast Real.mul_self_sqrt hr.le
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    he,h.spectral_theorem,Unitary.conjStarAlgAut_apply,←Matrix.smul_mul,←Matrix.mul_smul,←diagonal_smul]
  simp only [rotateDiag,U,lambdas,Complex.ofReal_mul,Pi.smul_def,smul_eq_mul,Function.comp_def]
  rfl

omit [DecidableEq ι] in
theorem scale_deviation (F : Matrix κ ι ℂ) (hb : 0 < b) (he : b*γ=t*ρ) :
    b*deviation γ F = ∑ i, (Real.sqrt (t*(ρ*lambdas F i))-Real.sqrt b)^2 := by
  rw [deviation,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc t,←he,mul_assoc b γ,Real.sqrt_mul hb.le,←mul_sub_one,
    mul_pow,Real.sq_sqrt hb.le]

end ManovaMoments
