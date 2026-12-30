module

public import Proofs.Classes
public import Proofs.Factors
public import Proofs.SmallTests

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {T : Type} [Group T]

abbrev D (p : ℕ) := Multiplicative (ZMod p × ZMod p)

def lin (a : K) (d : D p) := d.toAdd.1 • (1 : K) + d.toAdd.2 • a

@[simp] lemma lin_one : lin a (1 : D p) = 0 := by
  change (0 : ZMod p) • (1 : K) + (0 : ZMod p) • a = _
  simp

lemma lin_mul (a : K) (d e : D p) : lin a (d*e) = lin a d + lin a e := by
  simp only [lin,show (d*e).toAdd = d.toAdd+e.toAdd from rfl,Prod.fst_add,Prod.snd_add,add_smul]
  ac_rfl

@[simp] lemma lin_inv (a : K) (d : D p) : lin a d⁻¹ = -lin a d := by
  change (-d.toAdd.1) • (1 : K) + (-d.toAdd.2) • a = _
  erw [neg_smul,neg_smul,lin,neg_add]

def i (p : ℕ) : D p := Multiplicative.ofAdd (1,0)
def j (p : ℕ) : D p := Multiplicative.ofAdd (0,1)

@[simp] lemma lin_i : lin a (i p) = 1 := by simp [lin,i]
@[simp] lemma lin_j : lin a (j p) = a := by simp [lin,j]

lemma lin_zero (ha : Full p a) (d : D p) : lin a d = 0 ↔ d = 1 := by
  refine ⟨fun h => ?_,by rintro rfl; exact lin_one⟩
  have he : algebraMap (ZMod p) K d.toAdd.1 + algebraMap (ZMod p) K d.toAdd.2 * a = 0 := by
    simpa only [lin,Algebra.smul_def,mul_one] using h
  have hy : d.toAdd.2 = 0 := by
    by_contra hn
    apply ha (-(d.toAdd.2)⁻¹*d.toAdd.1)
    have hne := map_ne_zero_iff _ (algebraMap (ZMod p) K).injective |>.mpr hn
    erw [map_mul,map_neg,map_inv₀]
    apply mul_left_cancel₀ hne
    rw [← mul_assoc,mul_neg,mul_inv_cancel₀ hne,neg_one_mul]
    exact eq_neg_of_add_eq_zero_right he
  rw [hy,map_zero,zero_mul,add_zero] at he
  exact Multiplicative.toAdd.injective
    (Prod.ext ((map_eq_zero_iff _ (algebraMap _ _).injective).mp he) hy)

@[ext] structure H (p : ℕ) (a : K) where
  u : K
  v : K
  d : D p

namespace H
def coords (p : ℕ) (a : K) : H p a ≃ (K × K) × D p :=
  ⟨fun x => ((x.u,x.v),x.d),fun z => ⟨z.1.1,z.1.2,z.2⟩,fun _ => rfl,fun _ => rfl⟩

instance [Finite K] : Finite (H p a) := Finite.of_equiv _ (coords p a).symm

omit [Fact p.Prime] [Field K] [Algebra (ZMod p) K] in
lemma card (h : Nat.card K = p^n) (a : K) : Nat.card (H p a) = p^(2*n+2) := by
  rw [Nat.card_congr (coords p a),Nat.card_prod,Nat.card_prod,h]
  change p^n*p^n * Nat.card (ZMod p × ZMod p) = _
  rw [Nat.card_prod,Nat.card_zmod,← pow_add,← pow_two,two_mul,← pow_add]

instance : Mul (H p a) := ⟨fun x y => ⟨x.u+y.u,x.v+y.v+lin a x.d * y.u,x.d*y.d⟩⟩
instance : One (H p a) := ⟨⟨0,0,1⟩⟩
instance : Inv (H p a) := ⟨fun x => ⟨-x.u,-x.v+lin a x.d*x.u,x.d⁻¹⟩⟩
omit [Algebra (ZMod p) K] in
@[simp] lemma u_one : (1 : H p a).u = 0 := rfl
omit [Algebra (ZMod p) K] in
@[simp] lemma v_one : (1 : H p a).v = 0 := rfl
omit [Algebra (ZMod p) K] in
@[simp] lemma d_one : (1 : H p a).d = 1 := rfl
@[simp] lemma u_mul (x y : H p a) : (x*y).u = x.u+y.u := rfl
@[simp] lemma v_mul (x y : H p a) : (x*y).v = x.v+y.v+lin a x.d * y.u := rfl
@[simp] lemma d_mul (x y : H p a) : (x*y).d = x.d*y.d := rfl
@[simp] lemma u_inv (x : H p a) : x⁻¹.u = -x.u := rfl
@[simp] lemma v_inv (x : H p a) : x⁻¹.v = -x.v+lin a x.d*x.u := rfl
@[simp] lemma d_inv (x : H p a) : x⁻¹.d = x.d⁻¹ := rfl
instance : Group (H p a) where
  mul_assoc x y z := by
    apply H.ext
    · simp [add_assoc]
    · simp only [v_mul,d_mul,u_mul,lin_mul]; ring
    · simp [mul_assoc]
  one_mul x := by apply H.ext <;> simp
  mul_one x := by apply H.ext <;> simp
  inv_mul_cancel x := by
    apply H.ext
    · exact neg_add_cancel _
    · simp only [v_mul,v_inv,d_inv,lin_inv,v_one]; ring
    · exact inv_mul_cancel x.d

def proj (p : ℕ) (a : K) [Fact p.Prime] [Algebra (ZMod p) K] : H p a →* D p :=
  ⟨⟨H.d,rfl⟩,fun _ _ => rfl⟩

def z (p : ℕ) (a t : K) : H p a := ⟨0,t,1⟩
omit [Algebra (ZMod p) K] in
@[simp] lemma z_zero : z p a 0 = 1 := rfl
@[simp] lemma z_mul (x y : K) : z p a x * z p a y = z p a (x+y) := by
  apply H.ext <;> simp [z]
omit [Fact p.Prime] [Algebra (ZMod p) K] in
lemma z_inj : Function.Injective (z p a) := fun _ _ he => congrArg H.v he

open scoped commutatorElement
lemma comm (x y : H p a) : ⁅x,y⁆ = z p a (lin a x.d*y.u - lin a y.d*x.u) := by
  rw [commutatorElement_def]
  apply H.ext
  · simp [z]
  · simp only [z,v_mul,d_mul,v_inv,d_inv,u_inv,lin_mul,lin_inv]
    ring
  · change x.d*y.d*x.d⁻¹*y.d⁻¹ = 1
    exact (congrArg (fun w : D p => w*y.d⁻¹) (show x.d*y.d*x.d⁻¹ = y.d from
      (mul_inv_eq_iff_eq_mul.mpr (mul_comm _ _)))).trans (mul_inv_cancel _)

end H
end TwoProfiles.Planes
