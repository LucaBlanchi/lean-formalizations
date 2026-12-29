module
public import Proofs.OneParam
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Probe
variable (d : Probe G E)
variable {I : Type} {F : Ultrafilter I} {g : I → G} {r : I → ℝ} {v : E}
local notation "L" => (F : Filter I)
variable [LocallyCompactSpace G] [T2Space G] [FiniteDimensional ℝ E]
variable {x y : I → G} {u w : d.tangent}
open scoped ContDiff
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Jet (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  f : X → G
  J : X → X →L[ℝ] d.tangent
  cont : Continuous f
  smooth : ContDiff ℝ ∞ J
  ad : ContDiff ℝ ∞ (fun x => d.Ad (f x))
  back : ContDiff ℝ ∞ (fun x => d.Ad (f x)⁻¹)
  step : ∀ {I : Type} {F : Ultrafilter I} {x y : I → X} {r : I → ℝ} {a u : X},
    Tendsto x (F : Filter I) (𝓝 a) → Tendsto y (F : Filter I) (𝓝 a) →
    Tendsto (fun i => r i • (x i - y i)) (F : Filter I) (𝓝 u) →
    d.Speed F r (fun i => f (x i) * (f (y i))⁻¹) (J a u)

namespace Jet
variable {d}
def mul (f g : d.Jet X) : d.Jet X where
  f x := f.f x * g.f x
  J x := f.J x + (d.Ad (f.f x)).comp (g.J x)
  cont := f.cont.mul g.cont
  smooth := f.smooth.add (f.ad.clm_comp g.smooth)
  ad := by simp only [Ad_mul]; exact f.ad.clm_comp g.ad
  back := by simp only [mul_inv_rev,Ad_mul]; exact g.back.clm_comp f.back
  step := by
    intro I F x y r a u p q b
    have e := (f.step p q b).mul ((g.step p q b).conjugate ((f.cont.tendsto a).comp q))
    exact e.congr (Eventually.of_forall fun i => by simp [mul_assoc])

def inv (f : d.Jet X) : d.Jet X where
  f x := (f.f x)⁻¹
  J x := - (d.Ad (f.f x)⁻¹).comp (f.J x)
  cont := f.cont.inv
  smooth := (f.back.clm_comp f.smooth).neg
  ad := f.back
  back := by simp only [inv_inv];exact f.ad
  step := by
    intro I F x y r a u p q b
    have e := ((f.step p q b).conjugate ((f.cont.tendsto a).comp p).inv).inv
    exact e.congr (Eventually.of_forall fun i => by simp)

def pre (f : d.Jet X) (T : Y →L[ℝ] X) : d.Jet Y where
  f y := f.f (T y)
  J y := (f.J (T y)).comp T
  cont := f.cont.comp T.continuous
  smooth := (f.smooth.comp T.contDiff).clm_comp contDiff_const
  ad := f.ad.comp T.contDiff
  back := f.back.comp T.contDiff
  step := by
    intro I F x y r a u p q b
    exact f.step (u:=T u) ((T.continuous.tendsto a).comp p) ((T.continuous.tendsto a).comp q)
      (by simpa only [Function.comp_def,map_smul,map_sub] using (T.continuous.tendsto u).comp b)

def fixed (d : Probe G E) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (g : G) : d.Jet X where
  f _ := g
  J _ := 0
  cont := continuous_const
  smooth := contDiff_const
  ad := contDiff_const
  back := contDiff_const
  step := by intros; simp only [mul_inv_cancel,zero_apply]; exact Speed.one

def axis (d : Probe G E) (v : d.tangent) : d.Jet ℝ where
  f := (d.line v).α
  J _ := ContinuousLinearMap.toSpanSingleton ℝ v
  cont := (d.line v).cont
  smooth := contDiff_const
  ad := d.Ad_flow v
  back := by
    have e (x : ℝ) : ((d.line v).α x)⁻¹ = (d.line v).α (-x) := by
      exact inv_eq_of_mul_eq_one_right (by rw [← Flow.add,add_neg_cancel,Flow.zero])
    simp_rw [e];exact (d.Ad_flow v).comp contDiff_id.neg
  step := by
    intro I F x y r a u p q b
    have e := d.realVel v (r:=r) (by simpa using p.sub q :
      Tendsto (fun i => x i-y i) (F : Filter I) (𝓝 0)) b
    apply e.congr
    exact Eventually.of_forall fun i => by
      apply mul_right_cancel (b:=(d.line v).α (y i))
      rw [← Flow.add,sub_add_cancel,inv_mul_cancel_right]
end Jet
end Probe
end Gleason
