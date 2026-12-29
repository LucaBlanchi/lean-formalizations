module
public import Proofs.Primitive
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra


theorem c_add (a x y : K) : centre a (x+y) = centre a x * centre a y := by
  ext <;> simp [centre]

theorem points (a x : K) : point a x * point a x = centre a x := by
  rw [square]; simp [point]

theorem pc (a x y : K) : point a x * point a y = point a y * point a x := by
  ext <;> simp [point,add_comm x y,pair_com x y]

theorem c_shift (a x : K) : out a 0 * point a x = centre a (a*x) * (point a x * out a 0) := by
  ext <;> simp [point,out,centre]

theorem fixed {a : K} (ha : a ≠ 0) {g k : Box a} (h : g*k=k*g) (s : g.s = 1) :
    k.x = k.s • g.x := by
  have e := congrArg Box.z h
  simp only [mz,s,one_smul,add_comm k.z g.z,pair_com k.x g.x,add_right_inj] at e
  apply mul_left_cancel₀ ha
  rw [mul_smul_comm]
  exact e

variable {E : Type} [Group E]

theorem distinct {a : K} (p : Primitive a) (ha : a ≠ 0) (n : 3 ≤ Module.finrank F K)
    (ex : ∀ t : E, t*t = 1) (e : Box a × E ≃* Box a⁻¹ × E) : False := by
  let f : Box a →* Box a⁻¹ := (MonoidHom.fst _ _).comp
    (e.toMonoidHom.comp (MonoidHom.inl _ _))
  have inj : Function.Injective (fun x => f (centre a x)) := by
    intro x y he
    have unit (v : K) : (e (centre a v,1)).2 = 1 := by
      rw [← points]
      rw [show (point a v * point a v,(1:E)) = (point a v,1)*(point a v,1) by simp]
      rw [map_mul]; exact ex _
    have eq := e.injective (Prod.ext (x := e (centre a x,1)) (y := e (centre a y,1))
      he ((unit x).trans (unit y).symm))
    exact congrArg (fun w : Box a × E => w.1.z) eq
  have cen (x : K) : f (centre a x) = centre a⁻¹ ((f (centre a x)).z) := by
    rw [← points,map_mul,square]; rfl
  let B : K →+ K := {
    toFun x := (f (centre a x)).z
    map_zero' := by rw [show centre a 0 = 1 from rfl,map_one]; rfl
    map_add' x y := by rw [c_add,map_mul,cen x,cen y]; simp [centre] }
  have hi : Function.Injective B := by
    intro x y he
    exact inj ((cen x).trans ((congrArg (centre a⁻¹) he).trans (cen y).symm))
  let v (x : K) := f (point a x)
  have vs (x : K) : B x = (v x).x + (v x).s • (a⁻¹*(v x).x) := by
    change (f (centre a x)).z = _
    rw [← points,map_mul,square]; rfl
  have zero (x : K) : (v x).s = 0 := by
    rcases bit (v x).s with h|h
    · exact h
    have u (y : K) : (v y).x = (v y).s • (v x).x :=
      fixed (inv_ne_zero ha) (by unfold v; rw [← map_mul,← map_mul,pc]) h
    have small : Function.Injective (fun y => (v y).s) := by
      intro i j k
      apply hi
      dsimp only at k
      rw [vs i,vs j,u i,u j,k]
    have b := Fintype.card_le_of_injective _ small
    rw [Module.card_eq_pow_finrank (K := F) (V := K),show Fintype.card F = 2 by exact ZMod.card 2] at b
    have := Nat.pow_le_pow_right (by decide : 0 < 2) n
    omega
  have t (x : K) : B x = (v x).x := by rw [vs,zero,zero_smul,add_zero]
  let g := f (out a 0)
  have w (x : K) : g.s • (a⁻¹ * B x) = B (a*x) := by
    have l : g*v x = centre a⁻¹ (B (a*x)) * (v x*g) := by
      unfold g v
      rw [← map_mul,c_shift,map_mul,map_mul]
      exact congrArg (· * _) (cen _)
    have z := congrArg Box.z l
    simp only [mz,mx,centre,pair_l,add_zero,zero,zero_smul,add_comm (v x).z g.z,
      pair_com (v x).x g.x] at z
    rw [t]
    exact add_left_cancel (z.trans (add_comm _ _))
  apply no_inverse p n B hi
  intro x
  rcases bit g.s with h|h
  · have := w 1
    rw [h,zero_smul,mul_one,← B.map_zero] at this
    exact (ha (hi this.symm)).elim
  rw [← w,h,one_smul]
end TwoProfiles
