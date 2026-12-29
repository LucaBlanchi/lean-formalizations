module

public import Proofs.TwoSided
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {P : Mat ι} {γ : ℝ}

omit [DecidableEq ι] in
theorem sq_fro (A : Mat ι) : fro A ^ 2 ≤ (Fintype.card ι:ℝ)^2*energy A := by
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι)) (fun _ => (1:ℝ))
    (fun p => ‖A p.1 p.2‖^2)
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_pow,
    Fintype.sum_prod_type,←pow_mul,show 2*2=4 by rfl,mul_one,←sq,energy,fro] using hh

theorem Projection.fro_shift (h : Projection P) (ht : rt P = γ*Fintype.card ι) :
    fro (off γ P) = γ*(1-γ)*Fintype.card ι := by
  rw [fro_to_rt,off,conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    h.star,conjTranspose_one,sub_mul,mul_sub,mul_sub,h.idem,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.one_mul,rt_sub,rt_sub,rt_sub,rt_smul,rt_smul,rt_smul,
    ht,rt_one]
  ring

theorem Projection.energy_shift (h : Projection P) (hg : Density γ) :
    energy (off γ P) ≤ diagCost P γ + offFourth P := by
  have hh : ‖off γ P‖ ≤ 1 := by
    have h1 := projected h.star h.idem
    have h2 : ‖(1:Mat ι) - P‖ ≤ 1 := projected (by simp [h.star])
      (by rw [sub_mul,one_mul,mul_sub,h.idem,mul_one,sub_self,sub_zero])
    have e : off γ P = (1-γ:ℂ) • P - (γ:ℂ) • (1-P) := by
      rw [off,sub_smul,one_smul,smul_sub];abel
    rw [e]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hg.2),
      abs_of_nonneg hg.1]
    nlinarith [hg.1,hg.2]
  unfold energy diagCost offFourth
  rw [←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←sub_le_iff_le_add,←sum_sub_distrib,sum_eq_single i]
  · have hh' := pow_le_one₀ (norm_nonneg _) ((entry (off γ P) i i).trans hh) (n:=2)
    simp [off] at hh' ⊢
    nlinarith [pow_le_one₀ (norm_nonneg _) hh' (n:=2),sq_nonneg ‖P i i - γ‖]
  · intro j _ hj
    simp [off,one_apply,Ne.symm hj]
  simp

theorem Projection.floor [Nonempty ι] (h : Projection P) (hg : Density γ)
    (ht : rt P = γ*Fintype.card ι) :
    (γ*(1-γ))^2 ≤ diagCost P γ + offFourth P := by
  have hh := sq_fro (off γ P)
  rw [h.fro_shift ht,mul_pow,mul_comm] at hh
  exact (le_of_mul_le_mul_left hh (by positivity)).trans (h.energy_shift hg)

theorem frame_floor [Nonempty ι] (F : Matrix κ ι ℂ) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) :
    (γ*(1-γ))^2 ≤ subframeLoss γ F := by
  by_cases h : PosDef (F*Fᴴ)
  · obtain ⟨Z,hz,he',_⟩ := polar F h hg zero_lt_one
    have hs : Projection (Zᴴ*Z) := by
      constructor
      · rw [conjTranspose_mul,conjTranspose_conjTranspose]
      rw [←Matrix.mul_assoc,Matrix.mul_assoc Zᴴ Z,hz,Matrix.mul_one]
    have ht : rt (Zᴴ*Z) = γ*Fintype.card ι := by
      rw [rt,trace_mul_comm,hz,←rt,rt_one,hγ]
    refine le_trans (hs.floor ⟨hg.le,hg'⟩ ht) ?_
    rw [he']
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  have he : ¬ ∀ i, 0 < lambdas F i := fun hv =>
    h ((posSemidef_self_mul_conjTranspose F).isHermitian.posDef_iff_eigenvalues_pos.mpr hv)
  obtain ⟨i,hi⟩ := not_forall.mp he
  have hz : lambdas F i = 0 := le_antisymm (le_of_not_gt hi)
    ((posSemidef_self_mul_conjTranspose F).eigenvalues_nonneg i)
  apply le_trans _ (le_add_of_nonneg_right (add_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _) (offFourth_pos _)))
  refine le_trans ?_ (single_le_sum (f:=fun i => (Real.sqrt (γ*lambdas F i)-1)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  rw [hz,mul_zero,Real.sqrt_zero,zero_sub,neg_sq,one_pow]
  exact pow_le_one₀ (mul_nonneg hg.le (sub_nonneg.mpr hg')) (by nlinarith)

end ManovaMoments
