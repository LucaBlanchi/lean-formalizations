module

public import Proofs.BinaryFlat
public import Proofs.OptimalReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}


def BinaryEntries (d : ℕ) (Z : Matrix κ ι ℂ) : Prop :=
  ∀ i j, Z i j = (Real.sqrt d:ℂ)⁻¹ ∨ Z i j = -(Real.sqrt d:ℂ)⁻¹

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem BinaryEntries.norm {Z : Matrix κ ι ℂ} (h : BinaryEntries n Z) (i j) :
    ‖Z i j‖^2 = 1/(n:ℝ) := by
  rcases h i j with he|he <;>
    rw [he] <;> simp [Complex.norm_real,Real.norm_eq_abs,inv_pow,Real.sq_sqrt]

omit [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
theorem BinaryEntries.diag {Z : Matrix κ ι ℂ} (h : BinaryEntries n Z) (j) :
    (Zᴴ*Z) j j = (((Fintype.card κ:ℝ)/n:ℝ):ℂ) := by
  simp [diag_gram,squared,h.norm,div_eq_mul_inv]

theorem normalized [Nonempty ι] {A : Mat ι} (h : Flat A) :
    ∃ U : Mat ι, U*Uᴴ=1 ∧ BinaryEntries (Fintype.card ι) U ∧
      Circuit U (400*(1+Nat.log 2 (Fintype.card ι))*Fintype.card ι+2*Fintype.card ι) := by
  let N := Fintype.card ι
  refine ⟨(Real.sqrt N:ℂ)⁻¹ • A,?_,?_,h.fast.scale _⟩
  · have hh : (Real.sqrt N:ℂ)^2=(N:ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,h.energy,smul_smul,
      star_inv₀,Complex.star_def,Complex.conj_ofReal,←pow_two,inv_pow,hh,smul_smul,
      inv_mul_cancel₀ hn,one_smul]
  intro i j
  rcases h.sign i j with he|he <;> simp [he,N]

theorem rows [Nonempty ι] {A : Mat ι} (h : Flat A) (m) (hm : m ≤ Fintype.card ι) :
    ∃ Z : Matrix (Fin m) ι ℂ, Z*Zᴴ=1 ∧ BinaryEntries (Fintype.card ι) Z ∧
      offFourth (Zᴴ*Z) ≤ 1525 ∧
      Circuit Z (400*(1+Nat.log 2 (Fintype.card ι))*Fintype.card ι+6*Fintype.card ι) := by
  obtain ⟨U,hu,hb,hspeed⟩ := normalized h
  obtain ⟨S,hs,hc⟩ := fit_choose hu (fun i j => by
    rw [hb.norm];gcongr;norm_num) m hm
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe S,hs])).symm
  let B := picked U S
  let Z := B.submatrix e id
  have he : Zᴴ*Z = Bᴴ*B := by
    unfold Z
    rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  refine ⟨Z,?_,fun i j => hb (e i) j,?_,?_⟩
  case refine_3 =>
    have hh := hspeed.restrict (fun i => (e i : ι)) id
    exact hh.mono (by rw [Fintype.card_fin];omega)
  · unfold Z B
    rw [conjTranspose_submatrix,←submatrix_mul _ _ (⇑e) id _ bijective_id,
      picked_orth hu,submatrix_one_equiv]
  rw [centre,←he,fit_shift] at hc
  refine (le_add_of_nonneg_left (show 0 ≤ diagCost (Zᴴ*Z) _ from
    sum_nonneg fun _ _ => sq_nonneg _)).trans (hc.trans ?_)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : (m:ℝ) ≤ Fintype.card ι := by exact_mod_cast hm
  linarith


end Binary

end ManovaMoments
