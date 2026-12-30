module

public import Proofs.Frame
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

@[ext] structure G (C : Frame p K) (a : K) where
  v : C.V
  t : ZMod p

namespace G

def coords (C : Frame p K) (a : K) : G C a ≃ C.V × ZMod p where
  toFun x := (x.v,x.t)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (G C a) := Finite.of_equiv _ (coords C a).symm

lemma card (C : Frame p K) (a : K) : Nat.card (G C a) = Nat.card C.V * p := by
  rw [Nat.card_congr (coords C a),Nat.card_prod,Nat.card_zmod]

instance : Mul (G C a) :=
  ⟨fun x y => ⟨x.v + y.v + C.soc (x.t • (a * C.top y.v)), x.t + y.t⟩⟩
instance : One (G C a) := ⟨⟨0,0⟩⟩
instance : Inv (G C a) := ⟨fun x => ⟨-x.v + C.soc (x.t • (a * C.top x.v)), -x.t⟩⟩

@[simp] lemma v_one : (1 : G C a).v = 0 := rfl
@[simp] lemma t_one : (1 : G C a).t = 0 := rfl
@[simp] lemma v_mul (x y : G C a) : (x*y).v = x.v + y.v + C.soc (x.t • (a * C.top y.v)) := rfl
@[simp] lemma t_mul (x y : G C a) : (x*y).t = x.t+y.t := rfl
@[simp] lemma v_inv (x : G C a) : x⁻¹.v = -x.v + C.soc (x.t • (a * C.top x.v)) := rfl
@[simp] lemma t_inv (x : G C a) : x⁻¹.t = -x.t := rfl

instance : Group (G C a) where
  mul_assoc x y z := by
    ext
    · simp [C.ts,mul_add,add_smul,smul_add]
      abel
    · simp [add_assoc]
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by
    ext
    · simp only [v_mul,v_inv,t_inv,v_one]
      erw [neg_smul,map_neg]
      abel
    · exact neg_add_cancel x.t

def inc (C : Frame p K) (a : K) (x : C.V) : G C a := ⟨x,0⟩
def z (C : Frame p K) (a : K) (x : K) : G C a := inc C a (C.soc x)
def pivot (C : Frame p K) (a : K) (x : C.V) : G C a := ⟨x,1⟩

@[simp] lemma v_inc (x : C.V) : (inc C a x).v = x := rfl
@[simp] lemma t_inc (x : C.V) : (inc C a x).t = 0 := rfl
@[simp] lemma v_z (x : K) : (z C a x).v = C.soc x := rfl
@[simp] lemma t_z (x : K) : (z C a x).t = 0 := rfl
@[simp] lemma v_pivot (x : C.V) : (pivot C a x).v = x := rfl
@[simp] lemma t_pivot (x : C.V) : (pivot C a x).t = 1 := rfl

lemma inc_inj : Function.Injective (inc C a) := fun _ _ he => congrArg G.v he

lemma z_inj : Function.Injective (z C a) := ((inc_inj (C := C) (a := a)).comp C.inj)

@[simp] lemma inc_zero : inc C a 0 = 1 := rfl
@[simp] lemma z_zero : z C a 0 = 1 := by rw [z,map_zero,inc_zero]
@[simp] lemma inc_mul (x y : C.V) : inc C a x * inc C a y = inc C a (x+y) := by
  ext <;> simp
@[simp] lemma inc_inv (x : C.V) : (inc C a x)⁻¹ = inc C a (-x) := by ext <;> simp; exact neg_zero
@[simp] lemma z_mul (x y : K) : z C a x * z C a y = z C a (x+y) := by simp [z]
@[simp] lemma z_inv (x : K) : (z C a x)⁻¹ = z C a (-x) := by simp [z]

lemma inc_pow (x : C.V) (k : ℕ) : inc C a x ^ k = inc C a (k • x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,inc_mul,succ_nsmul]

lemma inc_p (x : C.V) : inc C a x ^ p = z C a (C.top x) := by rw [inc_pow,C.times]; rfl

lemma z_p (x : K) : z C a x ^ p = 1 := by rw [z,inc_p,C.ts,z_zero]

@[simp] lemma t_pow (x : G C a) (k : ℕ) : (x ^ k).t = k • x.t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,t_mul,ih,succ_nsmul]

@[simp] lemma t_zpow (x : G C a) (k : ℤ) : (x ^ k).t = k • x.t := by
  cases k <;> simp; rfl

@[simp] lemma top_mul (x y : G C a) : C.top (x*y).v = C.top x.v + C.top y.v := by
  simp [C.ts]

lemma v_pow (x : G C a) (k : ℕ) :
    (x^k).v = k • x.v + k.choose 2 • C.soc (x.t • (a*C.top x.v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,v_mul,t_pow,ih,Nat.choose_succ_succ,Nat.choose_one_right,succ_nsmul,
      add_nsmul,smul_assoc,map_nsmul]
    abel

lemma p_pow (x : G C a) : x ^ p =
    z C a (C.top x.v + (p.choose 2 : ZMod p) • (x.t • (a*C.top x.v))) := by
  ext
  · rw [v_pow,v_z,C.times,map_add,Nat.cast_smul_eq_nsmul,map_nsmul]
  · rw [t_pow,t_z,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

def defect (x y : G C a) := x.t • (a * C.top y.v) - y.t • (a * C.top x.v)

lemma conj (x y : G C a) : x*y*x⁻¹ = z C a (defect x y)*y := by
  rw [mul_inv_eq_iff_eq_mul]
  ext
  · simp [defect]
    abel
  · simp [add_comm]

lemma conj_inc (x : G C a) (u : C.V) :
    x*inc C a u*x⁻¹ = inc C a (u + C.soc (x.t • (a*C.top u))) := by
  rw [conj]
  simp [defect,z,add_comm]

lemma conj_z (x : G C a) (u : K) : x*z C a u*x⁻¹ = z C a u := by
  simp [conj,defect,C.ts]

end G
end TwoProfiles.Siblings
