module

public import Proofs.ConvexLawDecompose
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

def subgram (F : Matrix κ ι ℂ) (b : Bits ι) := (F*mask 0 b)ᴴ * (F*mask 0 b)

omit [DecidableEq κ] in
theorem subgram_psd (F : Matrix κ ι ℂ) (b : Bits ι) :
    PosSemidef (subgram F b) := posSemidef_conjTranspose_mul_self _

omit [DecidableEq κ] in
theorem subgram_factor (F : Matrix κ ι ℂ) (b : Bits ι) :
    subgram F b = (mask 0 b)ᴴ * (Fᴴ*F) * mask 0 b := by
  rw [subgram,conjTranspose_mul]; simp only [Matrix.mul_assoc]

def base (γ : ℝ) (V : Matrix κ ι ℂ) :=
  ((Real.sqrt γ⁻¹:ℝ):ℂ) • V

omit [Fintype ι] [DecidableEq ι] in
theorem base_gram (V : Matrix κ ι ℂ) (hg : 0 < γ) :
    (base γ V)ᴴ * base γ V = sandwich V (fun _ => γ⁻¹) := by
  have he : D (fun _ : κ => γ⁻¹) = ((γ⁻¹:ℝ):ℂ) • (1:Mat κ) := by
    rw [D,←diagonal_one,←diagonal_smul]
    simp only [Pi.smul_def,smul_eq_mul,mul_one]
  rw [sandwich,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,base,scaled_gram V (by positivity)]

omit [DecidableEq κ] in
theorem base_sub (V : Matrix κ ι ℂ) (hg : 0 < γ) (b : Bits ι) :
    subgram (base γ V) b = ((γ⁻¹:ℝ):ℂ) • subgram V b := by
  rw [subgram,base,Matrix.smul_mul,scaled_gram _ (by positivity)]
  rfl

omit [DecidableEq ι] in
theorem base_energy (V : Matrix κ ι ℂ) (hv : V*Vᴴ=1) (hg : 0 < γ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) :
    rt ((base γ V)ᴴ * base γ V) = Fintype.card ι := by
  rw [base_gram _ hg,sandwich_trace _ hv,sum_const,card_univ,nsmul_eq_mul,hγ]
  field_simp

omit [DecidableEq ι] [Fintype ι] in
theorem sandwich_affine (V : Matrix κ ι ℂ) (c d : κ → ℝ) (t : ℝ) :
    sandwich V (fun i => c i + t*d i) = sandwich V c + (t:ℂ) • sandwich V d := by
  unfold sandwich D
  rw [←Matrix.smul_mul,←Matrix.mul_smul,←Matrix.add_mul,←Matrix.mul_add,
    ←diagonal_smul,diagonal_add]
  simp only [Pi.smul_def,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]

def direction (V : Matrix κ ι ℂ) (d : κ → ℝ) (b : Bits ι) := sandwich (V*mask 0 b) d

theorem subgram_eq (F V : Matrix κ ι ℂ) (c : κ → ℝ) (he : Fᴴ*F = sandwich V c)
    (b : Bits ι) : subgram F b = direction V c b := by
  rw [subgram_factor,he,direction,sandwich,sandwich,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem ray (V : Matrix κ ι ℂ) (hv : V*Vᴴ=1) (hg : 0 < γ)
    (hγ : (Fintype.card κ:ℝ) = γ*Fintype.card ι) (d : κ → ℝ)
    (hd : ∑ i, d i = 0) (ht : ∀ i, 0 ≤ γ⁻¹+t*d i) :
    ∃ F : Matrix κ ι ℂ, rt (Fᴴ*F) = Fintype.card ι ∧
      ∀ b, subgram F b = subgram (base γ V) b + (t:ℂ) • direction V d b := by
  let c := fun i => γ⁻¹+t*d i
  let F := D (fun i => Real.sqrt (c i)) * V
  have hf : Fᴴ*F = sandwich V c := sandwich_root V c ht
  refine ⟨F,?_,fun b => ?_⟩
  · rw [hf,sandwich_trace _ hv]
    simp only [c,sum_add_distrib,←Finset.mul_sum,hd,mul_zero,add_zero,sum_const,
      card_univ,nsmul_eq_mul,hγ]
    field_simp
  rw [subgram_eq F V _ hf,subgram_eq _ _ _ (base_gram V hg)]
  exact sandwich_affine ..

end ConvexLaw

end ManovaMoments
