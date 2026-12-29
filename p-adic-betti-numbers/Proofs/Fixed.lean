module

public import Proofs.Compiler

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

theorem A_apply (n : ℕ) (f : Grid p M K) (x y : ZMod (p^M)) :
    (A p M K ^ n) f x y = f x (y + scale x * n) := by
  rw [A_right,← right_pow,a_pow]
  simp [right,mulx,muly]

theorem invariant {d : ℕ} {f : Grid p M K} (h : (A p M K ^ d) f=f)
    (x y z : ZMod (p^M)) : f x (y+d*z) = f x y := by
  obtain ⟨t,ht⟩ := (isUnit_shape x).exists_right_inv
  let n := (t*z).val
  have he : (A p M K ^ (d*n)) f=f := by
    rw [pow_mul]
    induction n with
    | zero => simp
    | succ i ih => rw [pow_succ',Module.End.mul_apply,ih,h]
  have e := congrFun (congrFun he x) y
  rw [A_apply,Nat.cast_mul] at e
  have hz : scale x * (d*n) = d*z := by
    unfold n
    rw [ZMod.natCast_zmod_val]
    change scale x*t = 1 at ht
    rw [mul_left_comm,← mul_assoc (scale x) t z,ht,one_mul]
  rwa [hz] at e

theorem dimension_A (K : Type) [Field K] (d : ℕ) [NeZero d] (hd : d ∣ p^M) :
    Module.finrank K (LinearMap.ker (A p M K ^ d - 1)) = p^M * d := by
  let π := ZMod.castHom hd (ZMod d)
  let f : (ZMod (p^M) → ZMod d → K) →ₗ[K] LinearMap.ker (A p M K ^ d - 1) :=
    { toFun := fun g => ⟨fun x y => g x (π y), by
        rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]
        funext x y
        rw [A_apply]
        simp⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hb : Function.Bijective f := by
    constructor
    · intro g k h
      funext x y
      have e : g x (π y.val)=k x (π y.val) :=
        congrFun (congrFun (congrArg Subtype.val h) x) y.val
      simpa using e
    · intro g
      refine ⟨fun x y => g.val x y.val,?_⟩
      apply Subtype.ext
      funext x y
      change g.val x ((π y).val : ZMod (p^M))=g.val x y
      have hy : (π y).val = y.val % d := by
        have h : π y=(y.val : ZMod d) := by rw [← map_natCast π y.val,ZMod.natCast_zmod_val]
        rw [h,ZMod.val_natCast]
      have h := g.property
      rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero] at h
      rw [hy,← invariant h x _ ((y.val/d : ℕ) : ZMod (p^M)),← Nat.cast_mul,
        ← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]
  rw [← (LinearEquiv.ofBijective f hb).finrank_eq,Module.finrank_pi_fintype]
  simp [ZMod.card]

theorem dimension_H [NeZero (p : K)] :
    Module.finrank K (LinearMap.ker (H p M K - 1)) = p^M := by
  have : NeZero ((p^M:ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  let f : (ZMod (p^M) → K) →ₗ[K] LinearMap.ker (H p M K - 1) :=
    { toFun := fun g => ⟨fun _ => g,by
        rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]
        funext x y
        rfl⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ he => congrFun (congrArg Subtype.val he) 0,?_⟩
    intro g
    have e : P p M K g.val = g.val := by
      rw [P_right]; exact cyc_id (by rw [← H_right]; exact LinearMap.mem_ker.mp g.property)
    refine ⟨g.val 0,?_⟩
    apply Subtype.ext
    funext x
    change g.val 0=g.val x
    rw [← e]
    rfl
  rw [← (LinearEquiv.ofBijective f hb).finrank_eq,Module.finrank_pi,ZMod.card]

end PadicBetti.Affine
