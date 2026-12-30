module

public import Proofs.PlaneDelta

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {T : Type} [Group T]

namespace H
open scoped commutatorElement

def bonus (b U V : K) (d : D p) :=
  r K d * s K d * U + (s K d)^2 * ((V+b*U)/2)

lemma bonus_rule (b U V : K) (d e : D p) (h : p = 2 → U = 0 ∧ V = 0) :
    bonus b U V (d*e) = bonus b U V d + bonus b U V e +
      lin b d * (s K e * U) + s K d * (r K e * U + s K e * V) := by
  by_cases hp : p = 2
  · rw [(h hp).1,(h hp).2]
    simp [bonus]
  have h2 : (2 : K) ≠ 0 := by
    have hn : (2 : ZMod p) ≠ 0 := by
      have hlt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
        rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hlt)
    exact (by simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr hn)
  simp only [bonus,r_mul,s_mul,lin_rs]
  field_simp
  ring

variable (f : T →* H p a) (x y : T) (S : K ≃ₗ[ZMod p] K) (b : K)

def amount (x : T) := delta a b S (f x).u

def adjust (t : T) : H p b :=
  ⟨S (f t).u + s K (f t).d * amount f S b x,
    S (f t).v + bonus b (amount f S b x) (amount f S b y) (f t).d,(f t).d⟩

def shifted (hx : (f x).d = i p) (hy : (f y).d = j p)
    (he : ∀ z ∈ W f, S (a*z) = b*S z) : T →* H p b where
  toFun := adjust f x y S b
  map_one' := by apply H.ext <;> simp [adjust,bonus]
  map_mul' t g := by
    have hz (hp : p = 2) (t : T) : amount f S b t = 0 :=
      sub_eq_zero.mpr (he _ ⟨t,.inl hp,rfl⟩).symm
    apply H.ext
    · simp only [adjust,map_mul,u_mul,d_mul,map_add,s_mul]
      ring
    · simp only [adjust,map_mul,v_mul,d_mul,map_add]
      rw [bonus_rule _ _ _ _ _ (fun hp => ⟨hz hp x,hz hp y⟩),mul_add (lin b (f t).d),
        delta_lin,delta_values f x y hx hy he g,amount,amount]
      ring
    · exact congrArg (fun w : H p a => w.d) (map_mul f t g)

lemma shifted_W (hx : (f x).d = i p) (hy : (f y).d = j p)
    (he : ∀ z ∈ W f, S (a*z) = b*S z) {B : Submodule (ZMod p) K}
    (hm : ∀ z, z ∈ W f ↔ S z ∈ B) :
    W (shifted f x y S b hx hy he) = B := by
  let g := shifted f x y S b hx hy he
  have eq (t : T) (h : p = 2 ∨ (f t).d = 1) : (g t).u = S (f t).u := by
    change S _ + s K _ * amount f S b x = _
    rcases h with hp|hd
    · have h0 : amount f S b x = 0 := sub_eq_zero.mpr (he _ ⟨x,.inl hp,rfl⟩).symm
      rw [h0,mul_zero,add_zero]
    · rw [hd,s_one,zero_mul,add_zero]
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [eq t ht,← hm]
    exact ⟨_,ht,rfl⟩
  obtain ⟨w,rfl⟩ := S.surjective u
  intro hw
  obtain ⟨t,ht,rfl⟩ := (hm _).mpr hw
  exact ⟨t,ht,eq t ht⟩

lemma adjust_inj (g : T →* H p a) (hx : (f x).d = i p) (e : adjust f x y S b = adjust g x y S b) : f = g := by
  have hd (t : T) : (f t).d = (g t).d := congrArg (fun z : H p b => z.d) (congrFun e t)
  have hu (t : T) : S (f t).u + s K (f t).d * amount f S b x =
      S (g t).u + s K (g t).d * amount g S b x := congrArg H.u (congrFun e t)
  have h0 := hu x
  rw [← hd,hx,s_i,zero_mul,zero_mul,add_zero,add_zero] at h0
  have hx' : amount f S b x = amount g S b x := congrArg (delta a b S) (S.injective h0)
  have ueq (t : T) : (f t).u = (g t).u := by
    have h := hu t
    rw [hd,hx'] at h
    exact S.injective (add_right_cancel h)
  apply MonoidHom.ext
  intro t
  refine H.ext (ueq t) ?_ (hd t)
  have hv := congrArg H.v (congrFun e t)
  simp only [adjust,amount,ueq,hd] at hv
  exact S.injective (add_right_cancel hv)

end H
end TwoProfiles.Planes
