module

public import Proofs.PlaneRank

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {T : Type} [Group T]

namespace H
open scoped commutatorElement

def r (K : Type) [Field K] [Algebra (ZMod p) K] (d : D p) :=
  algebraMap (ZMod p) K d.toAdd.1
def s (K : Type) [Field K] [Algebra (ZMod p) K] (d : D p) :=
  algebraMap (ZMod p) K d.toAdd.2

@[simp] lemma r_one : r K (1 : D p) = 0 := map_zero _
@[simp] lemma s_one : s K (1 : D p) = 0 := map_zero _
@[simp] lemma s_i : s K (i p) = 0 := map_zero _
@[simp] lemma s_j : s K (j p) = 1 := map_one _
@[simp] lemma r_mul (x y : D p) : r K (x*y) = r K x + r K y :=
  map_add (algebraMap (ZMod p) K) x.toAdd.1 y.toAdd.1
@[simp] lemma s_mul (x y : D p) : s K (x*y) = s K x + s K y :=
  map_add (algebraMap (ZMod p) K) x.toAdd.2 y.toAdd.2

lemma lin_rs (x : D p) : lin a x = r K x + s K x * a := by
  rw [lin,Algebra.smul_def,Algebra.smul_def,mul_one]; rfl

lemma axes (d : D p) : (i p)^d.toAdd.1.val * (j p)^d.toAdd.2.val = d := by
  apply Multiplicative.toAdd.injective
  change d.toAdd.1.val • ((1,0) : ZMod p × ZMod p) +
    d.toAdd.2.val • ((0,1) : ZMod p × ZMod p) = d.toAdd
  apply Prod.ext <;> simp [nsmul_eq_mul]

def delta (a b : K) (S : K ≃ₗ[ZMod p] K) : K →ₗ[ZMod p] K where
  toFun x := b*S x - S (a*x)
  map_add' x y := by rw [map_add,mul_add,mul_add,map_add]; abel
  map_smul' c x := by rw [map_smul,mul_smul_comm,mul_smul_comm,map_smul,smul_sub]; rfl

lemma delta_lin (S : K ≃ₗ[ZMod p] K) (a b x : K) (d : D p) :
    lin b d * S x = S (lin a d*x) + s K d * delta a b S x := by
  have he (c : ZMod p) (x : K) : S (algebraMap (ZMod p) K c * x) =
      algebraMap (ZMod p) K c * S x := by rw [← Algebra.smul_def,map_smul,Algebra.smul_def]
  rw [lin_rs,lin_rs,add_mul,mul_assoc,add_mul,mul_assoc,map_add,r,s,he,he]
  change _ = _ + _ * (b*S x - S (a*x))
  ring

lemma delta_values {S : K ≃ₗ[ZMod p] K}
    (f : T →* H p a) (x y : T) (hx : (f x).d = i p) (hy : (f y).d = j p)
    (he : ∀ z ∈ W f, S (a*z) = b*S z) (t : T) :
    delta a b S (f t).u = r K (f t).d * delta a b S (f x).u +
      s K (f t).d * delta a b S (f y).u := by
  let d := (f t).d
  let w := x^d.toAdd.1.val * y^d.toAdd.2.val
  have hw : (f w).d = d := by unfold w; rw [map_mul,d_mul,map_pow,map_pow,d_pow,d_pow,hx,hy,axes]
  have hz : (f (t*w⁻¹)).u ∈ W f :=
    ⟨_,.inr (by rw [map_mul,d_mul,map_inv,d_inv,hw]; exact mul_inv_cancel _),rfl⟩
  have hd : delta a b S (f (t*w⁻¹)).u = 0 := sub_eq_zero.mpr (he _ hz).symm
  rw [map_mul,u_mul,map_inv,u_inv,← sub_eq_add_neg,map_sub,sub_eq_zero] at hd
  rw [hd,show w = x^d.toAdd.1.val * y^d.toAdd.2.val from rfl,map_mul,u_mul,map_pow,map_pow,
    u_pow,u_pow,map_add,map_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),
    ← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    Algebra.smul_def,Algebra.smul_def]
  rfl

end H
end TwoProfiles.Planes
