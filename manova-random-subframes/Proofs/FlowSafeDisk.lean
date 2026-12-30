module

public import Proofs.FlowDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Flow
open Filter Topology Bias
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P A : Mat ι} {γ p s C K R a : ℝ} {e u z t : ℂ} {b : Bits ι}

theorem disk (hg : 0<γ) (hg' : γ<1) (hp : Density p) (hq : p<1)
    (hu : ‖u‖≤1/32) (he : ‖e‖≤2) (hl : Law γ p u e) (hc : 2 ≤ C) :
    Safe C γ p u e (step p u e) := by
  obtain ⟨h0,h1,h2⟩ := disk_first hp hu he
  have hf := h1.ne (by norm_num)
  have hr := h2.ne (by norm_num)
  obtain ⟨ha,hb,_⟩ := coordinate_eq hl h0 hf hr
  have ht : ‖step p u e‖ ≤ 4*‖u‖ := by
    rw [step,norm_div,norm_mul]
    calc
      _ ≤ ‖u‖/((1/2)*(1/2)) := by gcongr; exact h1.1;exact h2.1
      _ = _ := by ring
  have hh : ‖step p u e‖ ≤ 1/2 := by linarith
  have hg1 : ‖(γ:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg];exact hg'.le
  have hp1 : ‖(p:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.1];exact hp.2
  have hd : bounded 2 (mid γ p (step p u e)) := by
    apply ball
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) hg1).trans hp1)).trans hh
  refine ⟨make_coord hl h0 hf hr (hd.ne (by norm_num)),hc,hp,hg,hg',by linarith,ht,?_,?_,
    hd.mono (by norm_num) hc,?_⟩
  · rw [ha];exact (h1.inv (by norm_num)).mono (by norm_num) hc
  · rw [hb];exact (h2.inv (by norm_num)).mono (by norm_num) hc
  exact fun _ hs => disk_tilt ⟨hg.le,hg'.le⟩ ⟨hs.1,hs.2.trans hp.2⟩
    ((time_norm hq hs.2).trans hh) hc


end Flow

end ManovaMoments
