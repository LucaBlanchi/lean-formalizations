module

public import Proofs.EndGrid
public import Proofs.Scale

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter
variable {G : Type} [Group G] {s : G → Prop} {a b : G}

open ProfiniteFibres.Dilation

def axis : Z →* Plane where
  toFun x := .ofAdd (fun _ => x.toAdd)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma axis_inj : Function.Injective axis :=
  fun _ _ h => Multiplicative.toAdd.injective (congrFun (congrArg Multiplicative.toAdd h) 0)

lemma grid_map (f : Torus →* G) (hf : Function.Injective f) : Grid (f first) (f second) := by
  intro g h i j k l ha hb
  have he : f first ^ i * (f first ^ j)⁻¹ = f second ^ k * (f second ^ l)⁻¹ := by
    apply mul_left_cancel (a:=g)
    rw [← mul_assoc,← mul_assoc,ha,hb,mul_assoc,mul_assoc,mul_inv_cancel,mul_inv_cancel]
  rw [← map_pow,← map_pow,← map_pow,← map_pow,← map_inv,← map_inv,← map_mul,← map_mul] at he
  have hr := congrArg Prod.fst (hf he)
  have he' : (first^i* (first^j)⁻¹ : Torus) = 1 := Prod.ext (by simpa [second] using hr) (by simp [first])
  have h := mul_inv_eq_one.mp he'
  rw [← map_pow,← map_pow,h] at ha
  exact mul_right_cancel ha

variable {A B : Type} [CommGroup A] [Group B] [IsMulTorsionFree A]
  {α : B →* MulAut A}

theorem one_end (j : RankFour →* A) (hj : Function.Injective j)
    (U : Subgroup (Ext α)) [U.FiniteIndex] : OneEnd U := by
  let f : Torus →* U := (up U).comp (j.comp (axis.prodMap axis))
  have hi : Function.Injective f := (up_injective U).comp (hj.comp (axis_inj.prodMap axis_inj))
  have ha : Escapes (f first) := by
    intro x y he
    change f first ^ x = f first ^ y at he
    rw [← map_pow,← map_pow] at he
    have hh := congrArg (fun z : Torus => z.1.toAdd) (hi he)
    simpa [first] using hh
  have hb : Escapes (f second) := by
    intro x y he
    change f second ^ x = f second ^ y at he
    rw [← map_pow,← map_pow] at he
    have hh := congrArg (fun z : Torus => z.2.toAdd) (hi he)
    simpa [second] using hh
  apply grid_end ha hb ((Commute.all _ _).map f) (grid_map f hi)
  have hz : down U (f first) = 1 := rfl
  intro x
  exact fibre_commute U (by rw [map_mul,map_mul,map_inv,hz,mul_one,inv_mul_cancel]) hz

end ProfiniteFibres.Tower
