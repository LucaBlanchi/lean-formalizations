module

public import Proofs.Greedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem fit_shift (P : Mat ι) (γ : ℝ) :
    fit (off γ P) = diagCost P γ + offFourth P := by
  rw [fit,diagEnergy,diagCost,offFourth,offFourth]
  congr 1
  · simp [off]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i=j <;> simp [hij,off,one_apply]

theorem real_rows (m n : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    ∃ Z : Matrix (Fin m) (Fin n) ℂ, Z*Zᴴ = 1 ∧ (∀ i j, (Z i j).im = 0) ∧
      diagCost (Zᴴ*Z) ((m:ℝ)/n) + offFourth (Zᴴ*Z) ≤ 1525 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let w := Complex.exp (2*Real.pi*Complex.I/n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn.ne'
  let U := realTransform n w
  have hu : U*Uᴴ=1 := real_unit hn hw
  obtain ⟨S,hs,hb⟩ := fit_choose hu (by simpa only [Fintype.card_fin] using real_small hw)
    m (by simpa using hm)
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe S,hs])).symm
  let A := picked U S
  let Z := A.submatrix e id
  have he : Zᴴ*Z = Aᴴ*A := by
    rw [show Z = A.submatrix e id by rfl,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  refine ⟨Z,?_,fun i j => Complex.ofReal_im _,?_⟩
  · unfold Z A
    rw [conjTranspose_submatrix,←submatrix_mul _ _ (⇑e) id _ bijective_id,
      picked_orth hu,submatrix_one_equiv]
  rw [he,←fit_shift]
  rw [centre,hs,Fintype.card_fin] at hb
  refine hb.trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : (m:ℝ) ≤ n := by exact_mod_cast hm
  linarith

def realColumn (z : κ → ℂ) := ∀ i, (z i).im = 0
def squared (z : κ → ℂ) := ∑ i, ‖z i‖^2

theorem unit_factor [Nonempty κ] (z : κ → ℂ) (hz : realColumn z) :
    ∃ f : κ → ℂ, squared f = 1 ∧ realColumn f ∧ ∀ i, z i = f i * Real.sqrt (squared z) := by
  have hh : 0 ≤ squared z := sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : squared z = 0
  · obtain ⟨j⟩ := ‹Nonempty κ›
    refine ⟨fun i => if i=j then 1 else 0,?_,?_,?_⟩
    · simp [squared,ite_pow,apply_ite norm]
    · intro i;by_cases hi : i=j <;> simp [hi]
    intro i
    have hg := single_le_sum (f:=fun i => ‖z i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    change ‖z i‖^2 ≤ squared z at hg
    have hi : z i = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (z i)])
    simp [hi,h]
  refine ⟨fun i => z i / (Real.sqrt (squared z):ℂ),?_,?_,?_⟩
  · simp only [squared,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,
      ←Finset.sum_div]
    change squared z / Real.sqrt (squared z)^2 = 1
    rw [Real.sq_sqrt hh]
    exact div_self h
  · intro i; simp [Complex.div_im,hz i]
  intro i
  have he : (Real.sqrt (squared z):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hh.lt_of_ne (Ne.symm h))).ne'
  exact (div_mul_cancel₀ _ he).symm

end ManovaMoments
