module

public import Proofs.Plane

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {T : Type} [Group T]

namespace H
open scoped commutatorElement

lemma u_pow (x : H p a) (n : ℕ) : (x^n).u = n • x.u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,u_mul,ih,succ_nsmul]

lemma d_pow (x : H p a) (n : ℕ) : (x^n).d = x.d^n := map_pow (proj p a) x n

lemma z_pow (x : K) (n : ℕ) : z p a x ^ n = z p a (n • x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,z_mul,succ_nsmul]

lemma z_scale (B : Subgroup (H p a)) {u : K} (hu : z p a u ∈ B) (c : ZMod p) :
    z p a (c • u) ∈ B := by
  have hh := B.pow_mem hu c.val
  rwa [z_pow,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] at hh

def W (f : T →* H p a) : Submodule (ZMod p) K where
  carrier := {u | ∃ x, (p = 2 ∨ (f x).d = 1) ∧ (f x).u = u}
  zero_mem' := ⟨1,.inr (by simp),by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨x*y,?_,by rw [map_mul,u_mul]⟩
    by_cases h : p = 2
    · exact .inl h
    exact .inr (by rw [map_mul,d_mul,hx.resolve_left h,hy.resolve_left h,one_mul])
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    refine ⟨x^c.val,?_,by rw [map_pow,u_pow,← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_zmod_val]⟩
    exact hx.imp_right fun h => by rw [map_pow,d_pow,h,one_pow]

lemma square (hp : p = 2) (x : H p a) : x^2 = z p a (lin a x.d*x.u) := by
  subst p
  have h (x : K) : x+x = 0 := by
    rw [← two_smul ℕ,← Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]
  rw [pow_two]
  apply H.ext
  · exact h _
  · rw [v_mul,h,zero_add]; rfl
  · apply Multiplicative.toAdd.injective
    change x.d.toAdd + x.d.toAdd = 0
    rw [← two_smul ℕ,← Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]

lemma binary_image (hp : p = 2) (f : T →* H p a) (x : T) (hx : (f x).d = i p)
    (hw : W f = ⊤) [Finite K] :
    Nat.card K * Nat.card K ≤ Nat.card f.range * p := by
  have lift (y : K) : ∃ t, (f t).u = y := by
    obtain ⟨t,_,ht⟩ := (show y ∈ W f by rw [hw]; trivial)
    exact ⟨t,ht⟩
  choose t ht using lift
  have low (y : K) :
      z p a (y - (f (t y)).d.toAdd.2 • (a * (f x).u)) ∈ f.range := by
    have hu := f.range.pow_mem (show f x ∈ f.range from ⟨x,rfl⟩) 2
    rw [square hp,hx,lin_i,one_mul] at hu
    have hc : ⁅f x,f (t y)⁆ ∈ f.range := by
      rw [commutatorElement_def]
      exact ⟨x*t y*x⁻¹*(t y)⁻¹,by simp⟩
    rw [comm,hx,lin_i,one_mul,ht,lin,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc] at hc
    have he := f.range.mul_mem hc (z_scale _ hu (f (t y)).d.toAdd.1)
    rw [z_mul,show y - ((f (t y)).d.toAdd.1 • (f x).u +
      (f (t y)).d.toAdd.2 • (a * (f x).u)) + (f (t y)).d.toAdd.1 • (f x).u =
      y - (f (t y)).d.toAdd.2 • (a * (f x).u) by abel] at he
    exact he
  let k (y : K) := (f (t y)).d.toAdd.2
  let U (y : K) := z p a (y - k y • (a * (f x).u))
  let r (w : K × K) : f.range × ZMod p :=
    (⟨f (t w.1) * U w.2,f.range.mul_mem ⟨t w.1,rfl⟩ (low _)⟩,k w.2)
  have hi : Function.Injective r := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ he
    have hg : f (t u) * U v = f (t u') * U v' := congrArg (fun q => q.1.val) he
    have hk : k v = k v' := congrArg (fun z : f.range × ZMod p => z.2) he
    have hu := congrArg H.u hg
    simp only [u_mul,U,z,add_zero,ht] at hu
    subst u'
    have hv := z_inj (mul_left_cancel hg)
    rw [hk] at hv
    exact Prod.ext rfl (sub_left_inj.mp hv)
  simpa only [Nat.card_prod,Nat.card_zmod] using Nat.card_le_card_of_injective r hi

end H
end TwoProfiles.Planes
