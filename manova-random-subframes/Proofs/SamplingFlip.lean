module

public import Proofs.SamplingHinge
public import Proofs.SamplingExponential
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

variable {A B Q : Mat ι}

theorem hinge_aux (ha : A.PosSemidef) (hb : B.PosSemidef) (i : ι)
    (hq : Matrix.single i i (1:ℂ)*Q = Q) (he : B-A=Q+Qᴴ) {v : ℝ} (hv : 0 ≤ v) :
    test ha (hinge v) - test hb (hinge v) ≤ v+1 := by
  let D := (Matrix.single i i (1:ℂ) : Mat ι)
  have hd : Dᴴ=D := by simp [D]
  have hq' := congrArg Matrix.conjTranspose hq
  change (D*Q)ᴴ = Qᴴ at hq'
  rw [conjTranspose_mul,hd] at hq'
  apply rank_one ha hb (D+Q) _ i _ hv
  · have hh : A + (D+Q)ᴴ*(D+Q)-B = Dᴴ*D+Qᴴ*Q := by
      rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hd,hq',
        show D*Q=Q from hq,show B = Q+Qᴴ+A from sub_eq_iff_eq_add.mp he]
      abel
    rw [hh]
    exact (posSemidef_conjTranspose_mul_self D).add (posSemidef_conjTranspose_mul_self Q)
  intro j hj k
  rw [Matrix.add_apply,←hq]
  simp [D,Matrix.single,Ne.symm hj,Matrix.mul_apply]

omit [DecidableEq κ] in
theorem hinge_jump (F : Matrix κ ι ℂ) {v : ℝ} (hv : 0 ≤ v) :
    LipschitzBits (v+1) (sampleTest F (hinge v)) := by
  intro b i
  let D := (Matrix.single i i (1:ℂ) : Mat ι)
  let U := F*D
  let W := F*mask 0 (update b i false)
  let Q := Uᴴ*W + (1/2:ℂ) • (Uᴴ*U)
  have hh : D*Uᴴ=Uᴴ := by
    have hd : Dᴴ=D := by simp [D]
    have hi : D*D=D := by simp [D]
    rw [show U=F*D from rfl,conjTranspose_mul,hd,←Matrix.mul_assoc,hi]
  have hq : D*Q=Q := by
    unfold Q
    rw [Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc,←Matrix.mul_assoc D Uᴴ,hh]
  have hu : F*mask 0 (update b i true) = U+W := by
    rw [sub_eq_iff_eq_add.mp (jump_mask b i),Matrix.mul_add]
  have he : subgram F (update b i true) - subgram F (update b i false) = Q+Qᴴ := by
    rw [subgram,hu]
    change (U+W)ᴴ*(U+W)-Wᴴ*W = _
    unfold Q
    rw [conjTranspose_add,conjTranspose_add,conjTranspose_mul Uᴴ W,conjTranspose_smul,
      conjTranspose_mul Uᴴ U,conjTranspose_conjTranspose]
    simp only [Matrix.add_mul,Matrix.mul_add,star_div₀,star_one,star_ofNat]
    module
  rw [abs_sub_le_iff]
  exact ⟨hinge_aux (subgram_psd _ _) (subgram_psd _ _) i (Q:=-Q)
      (by rw [Matrix.mul_neg,hq]) (by rw [conjTranspose_neg,←neg_add,←he,neg_sub]) hv,
    hinge_aux (subgram_psd _ _) (subgram_psd _ _) i hq he hv⟩

end Sampling

end ManovaMoments
