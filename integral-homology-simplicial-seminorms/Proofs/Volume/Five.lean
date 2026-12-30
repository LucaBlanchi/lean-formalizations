module
public import Proofs.Volume.Jet

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

variable {f g : ℝ → ℂ} {x : ℝ} {a b : ℂ}

def five (z w : ℂ) : ℝ :=
  D z - D w + D (w/z) - D ((w*(1-z))/(z*(1-w))) + D ((1-z)/(1-w))

lemma five_d (hf : Good f x) (hg : Good g x) (ha : Good (1-f) x) (hb : Good (1-g) x)
    (h : f x ≠ g x) : HasDerivAt (fun t => five (f t) (g t)) 0 x := by
  have hc : Good (f-g) x := ⟨hf.smooth.sub hg.smooth,sub_ne_zero.mpr h⟩
  have d₁ := d_pair hf ha (Eventually.of_forall fun _ => rfl)
  have d₂ := d_pair hg hb (Eventually.of_forall fun _ => rfl)
  have d₃ := d_pair (hg.div hf) (hc.div hf) (by
    filter_upwards [hf.smooth.continuousAt.eventually_ne hf.regular] with t ht
    simp only [Pi.div_apply,Pi.sub_apply,sub_div,div_self ht])
  have d₄ := d_pair ((hg.mul ha).div (hf.mul hb)) (hc.div (hf.mul hb)) (by
    filter_upwards [hf.smooth.continuousAt.eventually_ne hf.regular,
      hb.smooth.continuousAt.eventually_ne hb.regular] with t ht hu
    change 1-g t*(1-f t)/(f t*(1-g t)) = (f t-g t)/(f t*(1-g t))
    change 1 - g t ≠ 0 at hu
    field_simp;ring)
  have d₅ := d_pair (ha.div hb) (hc.div hb) (by
    filter_upwards [hb.smooth.continuousAt.eventually_ne hb.regular] with t ht
    change 1-(1-f t)/(1-g t) = (f t-g t)/(1-g t)
    change 1 - g t ≠ 0 at ht
    field_simp;ring)
  have e := ((((d₁.sub d₂).add d₃).sub d₄).add d₅)
  rw [hg.jet_div hf,hc.jet_div hf,(hg.mul ha).jet_div (hf.mul hb),hc.jet_div (hf.mul hb),
    hf.jet_mul hb,hg.jet_mul ha,ha.jet_div hb,hc.jet_div hb] at e
  convert e using 1
  · rfl
  simp only [area,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  ring

end ZeroSeminorm.Vol
