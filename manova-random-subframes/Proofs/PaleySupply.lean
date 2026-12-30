module

public import Proofs.PaleyTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ} {Q : Mat ι}

theorem samples (l : ℕ) : ∃ w : Sample l, supplied w := by
  let q := levels l
  have hn : 1 < Fintype.card q.I := by rw [q.size];exact order_large l
  obtain ⟨κ,_,_,B,h1,h2⟩ := projection_rows (q.base.projection hn)
  let F (s : ℝ) := (Real.sqrt 2:ℂ) • (B * (q.U s)ᴴ)
  have hc : Continuous F := by
    have hu := q.cont
    unfold F;fun_prop
  have hd : ((1/2:ℝ):ℂ)*((Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)) = 1 := by
    rw [←sq,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hf (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      Bias.ETF (1/2) (F s) ∧ Bias.phase (1/2) (gram (1/2) (F s)) = q.U s*q.M*(q.U s)ᴴ := by
    unfold F
    apply (q.moved s hs).etf hn
    · rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,smul_smul,mul_assoc,hd,one_smul,conjTranspose_mul,conjTranspose_conjTranspose,
        ←Matrix.mul_assoc,Matrix.mul_assoc B,mul_eq_one_comm.mp (q.unit s hs),Matrix.mul_one,h1]
    rw [gram,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,smul_smul,mul_assoc,hd,one_smul,conjTranspose_mul,conjTranspose_conjTranspose,
      ←Matrix.mul_assoc,Matrix.mul_assoc _ Bᴴ B,h2,proj_turn (q.unit s hs)]
  have he := (hf 0 ⟨le_rfl,zero_le_one⟩).1.1.aspect_real
  rw [q.size,order_eq,Nat.cast_add] at he
  have hk : Fintype.card κ=rankAt l := by
    exact_mod_cast (show (Fintype.card κ:ℝ)=rankAt l by linarith)
  refine ⟨⟨q.I,κ,F,q.size,hk,hc,fun s hs => (hf s hs).1⟩,?_⟩
  intro s hs x hx
  change transformed (Bias.phase (1/2) (gram (1/2) (F s))) x = _
  rw [(hf s hs).2]
  exact q.det s hs x hx


end Paley

end ManovaMoments
