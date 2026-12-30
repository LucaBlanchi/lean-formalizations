module

public import Proofs.Numerals
public import Proofs.Waves
public import Proofs.TightLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {m n : ℕ} [NeZero n] {w : ℂ}

theorem waves_gram (hw : IsPrimitiveRoot w n) (S : Finset (Fin n))
    (hs : ∀ k ∈ S, -k ∈ S) :
    (picked (waves n w) S)ᴴ * picked (waves n w) S = (picked (dft n w) S)ᴴ * picked (dft n w) S := by
  ext i j
  have hh := waves_sum hw S hs i j
  rw [sum_subtype S (p:=fun k => k ∈ S) (fun _ => Iff.rfl) (fun k => rowTerm (waves n w) k i j),
    sum_subtype S (p:=fun k => k ∈ S) (fun _ => Iff.rfl) (fun k => rowTerm (dft n w) k i j)] at hh
  exact hh

theorem dft_squared (hw : IsPrimitiveRoot w n) (i j : Fin n) : ‖dft n w i j‖^2 = 1/n := by
  simp only [dft,of_apply,norm_div,norm_pow,hw.norm'_eq_one (NeZero.ne _),one_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow]
  rw [Real.sq_sqrt (by positivity)]

attribute [local instance] twoAtLeastTwo in
def harmonicFrame (m n : ℕ) [NeZero n] (T : Finset (Fin n)) (e : Fin m ≃ harmonics m T) :
    Matrix (Fin m) (Fin n) ℂ :=
  ((Real.sqrt ((m:ℝ)/n)⁻¹:ℝ):ℂ) •
    (waves n (Complex.exp (2*Real.pi*Complex.I/n))).submatrix (fun i => (e i).val) id

theorem harmonic_choice (hm : 0 < m) (hmn : m < n) :
    ∃ T ⊆ positiveBand n, T.card = m/2 ∧ ∃ e : Fin m ≃ harmonics m T,
      Tight ((m:ℝ)/n) (harmonicFrame m n T e) ∧
      (∀ i j, (harmonicFrame m n T e i j).im = 0) ∧
      subframeLoss ((m:ℝ)/n) (harmonicFrame m n T e) ≤ 21400 := by
  have hn := hm.trans hmn
  let w := Complex.exp (2*Real.pi*Complex.I/n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨T,ht,hc,hfit⟩ := harm_choose m (dft_unit hn hw)
    (fun i j => by rw [dft_squared hw];gcongr;norm_num) hmn
  let S := harmonics m T
  have hs : S.card=m := by rw [harmonics_card m ht,hc];omega
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe S,hs])).symm
  let Z := (picked (waves n w) S).submatrix e id
  have hz : Z*Zᴴ = 1 := by
    unfold Z
    rw [conjTranspose_submatrix,←submatrix_mul _ _ (⇑e) id _ bijective_id,
      picked_orth (waves_unit hw),submatrix_one_equiv]
  have he : Zᴴ*Z = (picked (dft n w) S)ᴴ * picked (dft n w) S := by
    unfold Z
    rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id,
      waves_gram hw S (fun k hk => (harmonics_symm m T k).mpr hk)]
  have hd (i : Fin n) : (Zᴴ*Z) i i = ((m:ℝ)/n:ℝ) := by
    rw [he,diag_gram]
    simp only [squared,picked,submatrix_apply,id_eq,dft_squared hw,sum_const,
      card_univ,nsmul_eq_mul,Fintype.card_coe,hs,mul_one_div]
  obtain ⟨hf,hg⟩ := stretch Z hz (by positivity : 0 < (m:ℝ)/n) hd
  refine ⟨T,ht,hc,e,hf,?_,?_⟩
  · intro i j
    simp [harmonicFrame,waves,Complex.mul_im]
  erw [hf.loss,hg,he]
  rw [centre,Fintype.card_fin,fit_shift] at hfit
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)).trans hfit

end ManovaMoments
