module
public import Proofs.Pencil.Special
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

open scoped commutatorElement
variable {b c : Net K V W}

theorem centre_x (h2 : (2:K) ≠ 0) (hn : Nondeg c) (e : Box b ≃* Box c)
    (z : Dual K W) : (e (central b z)).x = 0 := by
  apply (centre_iff h2 hn _).mp
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨a,rfl⟩ := e.surjective g
  rw [← map_mul,← map_mul]
  congr 1
  ext <;> simp [add_comm]

theorem quotient_x (h2 : (2:K) ≠ 0) (hn : Nondeg c) (e : Box b ≃* Box c)
    (g : Box b) : (e g).x = (e (point b g.x)).x := by
  have hh : point b g.x * central b g.z = g := by ext <;> simp
  conv_lhs => rw [← hh,map_mul,mx,centre_x h2 hn,add_zero]

def quotientAdd (h2 : (2:K) ≠ 0) (hn : Nondeg c) (e : Box b ≃* Box c) : V →+ V where
  toFun x := (e (point b x)).x
  map_zero' := by change (e 1).x = 0; simp
  map_add' x y := by
    have hh := quotient_x h2 hn e (point b x * point b y)
    simpa using hh.symm

def centreAdd (h2 : (2:K) ≠ 0) (hn : Nondeg c) (e : Box b ≃* Box c) :
    Dual K W →+ Dual K W where
  toFun z := (e (central b z)).z
  map_zero' := by change (e 1).z = 0; simp
  map_add' z u := by
    rw [central_add,map_mul,mz,centre_x h2 hn]
    ext; simp

theorem transport_bracket (h2 : (2:K) ≠ 0) (hb : Nondeg b)
    (e : Box b ≃* Box c) (x y : V) :
    centreAdd h2 hb e.symm (bracket c (e (point b x)).x (e (point b y)).x) =
      bracket b x y := by
  have he : ⁅e (point b x), e (point b y)⁆ = e ⁅point b x,point b y⁆ := by
    simp [commutatorElement_def]
  rw [comm,comm,point_x,point_x] at he
  have hz := congrArg (fun g => (e.symm g).z) he
  rw [e.symm_apply_apply,central_z] at hz
  change centreAdd h2 hb e.symm ((2:K) • _) = _ at hz
  rw [two_smul,map_add,← two_smul K] at hz
  exact smul_right_injective _ h2 hz

def Carries (b c : Net K V W) (P : V →ₗ[K] V) (T : Dual K W →ₗ[K] Dual K W) :=
  ∀ x y, T (bracket c (P x) (P y)) = bracket b x y

theorem carries_unique {d : Net K V W} {P : V →ₗ[K] V} {T : Dual K W →ₗ[K] Dual K W}
    (h : Carries b c P T) (g : Carries d c P T) : b = d := by
  ext l x y
  exact DFunLike.congr_fun ((h x y).symm.trans (g x y)) l

theorem rescale {P : V →ₗ[K] V} {T : Dual K W →ₗ[K] Dual K W}
    (h : Carries b c P T) (u : Kˣ) : Carries b c ((u:K) • P) (((u:K)⁻¹)^2 • T) := by
  intro x y
  have e : bracket c ((u:K) • P x) ((u:K) • P y) = (u:K)^2 • bracket c (P x) (P y) := by
    ext; simp [sq,mul_assoc]
  rw [LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,e,map_smul,h,
    inv_pow,inv_smul_smul₀ (pow_ne_zero _ u.ne_zero)]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]

theorem iso_carries {a d : Net (ZMod p) V W} (h2 : (2 : ZMod p) ≠ 0)
    (ha : Nondeg a) (hd : Nondeg d) (e : Box a ≃* Box d) :
    ∃ (P : V →ₗ[ZMod p] V) (T : Dual (ZMod p) W →ₗ[ZMod p] Dual (ZMod p) W),
      Function.Injective P ∧ Carries a d P T := by
  refine ⟨(quotientAdd h2 hd e).toZModLinearMap p,(centreAdd h2 ha e.symm).toZModLinearMap p,?_,
    transport_bracket h2 ha e⟩
  have hi (x : V) : quotientAdd h2 ha e.symm (quotientAdd h2 hd e x) = x := by
    simpa [quotientAdd] using (quotient_x h2 ha e.symm (e (point a x))).symm
  exact Function.LeftInverse.injective (g := quotientAdd h2 ha e.symm) hi

end WordTests.Pencil
