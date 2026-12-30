module

public import Proofs.Cut

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests H
open scoped commutatorElement
variable {n : ℕ} {K : Type} [Field K] [Algebra F K] {a b : K}

namespace Cut
variable (C : Cut a)

def y := a - C.l (a*a) • (1 : K)

lemma ly : C.l C.y = 1 := by erw [y,map_sub,map_smul,C.one,smul_zero,sub_zero,C.alpha]

lemma lay : C.l (a*C.y) = 0 := by
  erw [y,mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,C.alpha,smul_eq_mul,mul_one,sub_self]

def U (u : K) := C.l u = 0 ∧ C.l (a*u) = 0

def core (u : K) := u - C.l (a*u) • (1 : K) - C.l u • C.y

lemma core_U (u : K) : C.U (C.core u) := by
  unfold core U
  constructor
  · erw [map_sub,map_sub,map_smul,map_smul,C.one,C.ly,smul_zero,smul_eq_mul,mul_one,sub_zero,sub_self]
  · erw [mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,map_sub,map_sub,map_smul,
      map_smul,C.lay,C.alpha,smul_zero,smul_eq_mul,mul_one,sub_self,sub_zero]

lemma on_X : (C.lift 1).val.d = i 2 := by simp [lift,i,mul_one,C.alpha,C.one]
lemma on_Y : (C.lift C.y).val.d = j 2 := by simp [lift,j,C.ly,C.lay]
lemma on_U {u : K} (hu : C.U u) : (C.lift u).val.d = 1 := by
  change Multiplicative.ofAdd (C.l (a*u),C.l u) = _
  rw [hu.1,hu.2]; rfl

lemma two_U [Finite K] (h : 16 < Nat.card K) (g : K → D 2) :
    ∃ u v, C.U u ∧ C.U v ∧ u ≠ v ∧ g u = g v := by
  by_contra! hn
  let f (t : K) : D 2 × (F × F) := (g (C.core t),C.l (a*t),C.l t)
  have hi : Function.Injective f := by
    intro x y he
    have hg : g (C.core x) = g (C.core y) := congrArg Prod.fst he
    have heq : C.core x = C.core y :=
      byContradiction fun hh => hn _ _ (C.core_U _) (C.core_U _) hh hg
    unfold core at heq
    have hc : (C.l (a*x),C.l x) = (C.l (a*y),C.l y) := congrArg Prod.snd he
    rw [(Prod.mk.inj hc).1,(Prod.mk.inj hc).2] at heq
    exact sub_left_inj.mp (sub_left_inj.mp heq)
  have le := Nat.card_le_card_of_injective f hi
  change Nat.card K ≤ Nat.card ((F × F) × (F × F)) at le
  simp only [Nat.card_prod,show Nat.card F = 2 from Nat.card_zmod 2] at le
  exact h.not_ge le

lemma square_x : (C.lift 1).val^2 = z 2 a 1 := by
  rw [square rfl,C.on_X,lin_i,one_mul]; rfl

lemma comm_t {u : K} (hu : C.U u) :
    ⁅(C.lift 1).val,(C.lift u).val⁆ = z 2 a u := by
  rw [H.comm,C.on_X,C.on_U hu,lin_i,lin_one,one_mul,zero_mul,sub_zero]; rfl

lemma upper_zero (f : C.P →* H 2 b) (x : C.P) (h : x.val.u = 0) (hd : x.val.d = 1) :
    (f x).u = 0 ∧ (f x).d = 1 := by
  let c := C.l (a*x.val.v)
  have hv : C.l x.val.v = 0 := by rw [((C.mem _).mp x.2).2.2,hd]; rfl
  have hw : C.U (x.val.v-c • 1) := by
    constructor
    · erw [map_sub,map_smul,hv,C.one,smul_zero,sub_zero]
    · erw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,C.alpha,smul_eq_mul,mul_one,sub_self]
  let g := C.lift 1
  let t := C.lift (x.val.v-c • 1)
  have he : x = ⁅g,t⁆ * (g^2)^c.val := by
    apply Subtype.ext
    change x.val = ⁅(C.lift 1).val,(C.lift _).val⁆ * ((C.lift 1).val^2)^c.val
    rw [C.comm_t hw,C.square_x,z_pow,← Nat.cast_smul_eq_nsmul F,ZMod.natCast_zmod_val,
      z_mul,sub_add_cancel]
    exact H.ext h rfl hd
  rw [he,map_mul,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
    ← commutatorElement_def,H.comm,map_pow,map_pow,square rfl,z_pow,z_mul]
  exact ⟨rfl,rfl⟩

end Cut
end TwoProfiles.Planes
