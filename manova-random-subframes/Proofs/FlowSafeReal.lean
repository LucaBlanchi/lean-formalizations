module

public import Proofs.FlowRealTilt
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

theorem real_bounded {x : ℝ} (hc : 2 ≤ C) (h1 : 1 ≤ x) (h2 : x ≤ C) :
    bounded C x := by
  rw [bounded,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  exact ⟨le_trans ((div_le_one (by linarith : 0<C)).mpr (by linarith)) h1,h2⟩

theorem positive {v y : ℝ} (hg : 0<γ) (hg' : γ<1) (hp : Density p) (hq : p<1)
    (hu : 0 ≤ v) (he : Density y) (hl : Law γ p v y) (hc : 2 ≤ C) (hv : 1+v ≤ C) :
    Safe C γ p v y (step p v y) := by
  let f := 1+p*v*(1-y)/(1+v*y)
  let r := 1+(1-p)*v*y
  let t := v/(f*r)
  have hc' : 0<C := by linarith
  have hp0 := hp.1
  have hp1 := hp.2
  have hy0 := he.1
  have hy1 := he.2
  have hq0 := sub_nonneg.mpr hp1
  have hy2 := sub_nonneg.mpr hy1
  have hf1 : 1 ≤ f := le_add_of_nonneg_right (by positivity)
  have hr1 : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hf2 : f ≤ C := by
    refine le_trans (add_le_add le_rfl ?_) hv
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans
      ((mul_le_of_le_one_right (by positivity) (sub_le_self 1 hy0)).trans
        (mul_le_of_le_one_left hu hp1))
  have hr2 : r ≤ C := by
    refine le_trans (add_le_add le_rfl ?_) hv
    exact (mul_le_of_le_one_right (by positivity) hy1).trans
      (mul_le_of_le_one_left hu (sub_le_self 1 hp0))
  have ht : 0 ≤ t := div_nonneg hu (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hf1 hr1))
  have ht' : t ≤ v := div_le_self hu (one_le_mul_of_one_le_of_one_le hf1 hr1)
  have hf : first p v y = f := by unfold first f;push_cast;rfl
  have hr : last p v y = r := by unfold last r;push_cast;rfl
  have hz : step p v y = t := by rw [step,hf,hr];simp [t]
  have hb : bounded C (first p v y) := hf.symm ▸ real_bounded hc hf1 hf2
  have hb' : bounded C (last p v y) := hr.symm ▸ real_bounded hc hr1 hr2
  have hd : bounded C (mid γ p (step p v y)) := by
    rw [hz,show mid γ p t = ((1+γ*p*t:ℝ):ℂ) by unfold mid;push_cast;rfl]
    apply real_bounded hc (le_add_of_nonneg_right (by positivity))
    exact (add_le_add le_rfl ((mul_le_of_le_one_left ht
      ((mul_le_of_le_one_left hp0 hg'.le).trans hp1)).trans ht')).trans hv
  have h0 : 1 + (v:ℂ)*y ≠ 0 := by
    simpa using (show (((1+v*y:ℝ):ℂ)) ≠ 0 by exact_mod_cast (by positivity : 1+v*y≠0))
  obtain ⟨ha,hb0,_⟩ := coordinate_eq hl h0 (hb.ne hc') (hb'.ne hc')
  have hla : bounded C (lft γ p (step p v y)) := by rw [ha];exact hb.inv hc'
  have hra : bounded C (rgt γ p (step p v y)) := by rw [hb0];exact hb'.inv hc'
  have hn : ‖step p v y‖=t := by rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  refine ⟨make_coord hl h0 (hb.ne hc') (hb'.ne hc') (hd.ne hc'),hc,hp,hg,hg',
    by linarith,by rw [hn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu];linarith,
    hla,hra,hd,?_⟩
  rw [hz]
  intro s hs
  refine real_tilt ⟨hg.le,hg'.le⟩ hp hq ht hc ?_ ?_ hs
  · have hh := (one_div_le_one_div_of_le (zero_lt_one.trans_le hf1) hf2)
    rw [hz,hf,show lft γ p t = (left γ p t:ℂ) by simp [lft,left],←Complex.ofReal_inv,
      Complex.ofReal_inj] at ha
    rwa [ha,←one_div]
  have hh := (one_div_le_one_div_of_le (zero_lt_one.trans_le hr1) hr2)
  rw [hz,hr,show rgt γ p t = (right γ p t:ℂ) by simp [rgt,right],←Complex.ofReal_inv,
    Complex.ofReal_inj] at hb0
  rwa [hb0,←one_div]


end Flow

end ManovaMoments
