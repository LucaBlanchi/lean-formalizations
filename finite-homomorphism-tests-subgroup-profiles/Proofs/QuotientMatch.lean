module

public import Proofs.Central

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

variable {W V : Submodule (ZMod p) K}
open G

abbrev Kernel (X : Type) [Group X] := {N : Subgroup X // N.Normal ∧ N ≠ ⊥}

def QuotMatching (X Y : Type) [Group X] [Group Y] :=
  ∃ e : Kernel X ≃ Kernel Y, ∀ N : Kernel X,
    let _hN : N.val.Normal := N.property.1
    let _hM : (e N).val.Normal := (e N).property.1
    Nonempty (X ⧸ N.val ≃* Y ⧸ (e N).val)

def bottom (N : Subgroup (G C a)) : Submodule (ZMod p) K where
  carrier := {x | z C a x ∈ N}
  zero_mem' := by change z C a 0 ∈ N; rw [z_zero]; exact N.one_mem
  add_mem' {x y} hx hy := by
    change z C a (x+y) ∈ N
    rw [← z_mul]
    exact N.mul_mem hx hy
  smul_mem' c x hx := by
    have e (k : ℕ) : z C a x ^ k = z C a (k • x) := by
      rw [z,inc_pow,z,map_nsmul]
    change z C a (c • x) ∈ N
    have hh := N.pow_mem (show z C a x ∈ N from hx) c.val
    rwa [e,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] at hh

lemma bottom_ne (ha : a ≠ 0) (N : Kernel (G C a)) : bottom N.val ≠ ⊥ := by
  intro h
  have hn (x : K) (hx : z C a x ∈ N.val) : x = 0 := by
    have e : x ∈ bottom N.val := hx
    rw [h] at e
    exact e
  apply N.2.2
  apply bot_unique
  intro y hy
  have hc : y ∈ Subgroup.center (G C a) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have he := N.val.mul_mem (N.2.1.conj_mem y hy g) (N.val.inv_mem hy)
    rw [conj,mul_inv_cancel_right] at he
    have hz := hn _ he
    exact mul_inv_eq_iff_eq_mul.mp (by rw [conj,hz,z_zero,one_mul])
  rw [center ha] at hc
  obtain ⟨x,rfl⟩ := hc
  rw [hn _ hy,z_zero]
  exact Subgroup.one_mem _

namespace DualMatch
variable (d : DualMatch (ZMod p) a b)

def lift (C : Frame p K) (W : Submodule (ZMod p) K) := (C.lift_equiv (d.S W)).choose

lemma lift_top (W : Submodule (ZMod p) K) (x : C.V) :
    C.top (d.lift C W x) = d.S W (C.top x) :=
  (C.lift_equiv (d.S W)).choose_spec.1 x

lemma lift_soc (W : Submodule (ZMod p) K) (x : K) :
    d.lift C W (C.soc x) = C.soc (d.S W x) :=
  (C.lift_equiv (d.S W)).choose_spec.2 x

def back (C : Frame p K) (W : Submodule (ZMod p) K) : G C b ≃ G C a where
  toFun x := ⟨(d.lift C W).symm x.v,x.t⟩
  invFun x := ⟨d.lift C W x.v,x.t⟩
  left_inv _x := G.ext (AddEquiv.apply_symm_apply _ _) rfl
  right_inv _x := G.ext (AddEquiv.symm_apply_apply _ _) rfl

lemma defect_in (N : Subgroup (G C a)) (hn : bottom N ≠ ⊥) (x y : G C b) :
    ∃ w ∈ bottom N, d.back C (bottom N) (x*y) =
      z C a w * (d.back C (bottom N) x * d.back C (bottom N) y) := by
  let W := bottom N
  let t := d.lift C W
  let S := d.S W
  let D := S (a*C.top (t.symm y.v)) - b*S (C.top (t.symm y.v))
  have hd : D ∈ d.mate W := d.intertwine _ hn _
  let w := S.symm (-(x.t • D))
  have hw : w ∈ W := (d.mem _ _).mpr (by
    change S (S.symm _) ∈ _
    rw [S.apply_symm_apply]
    exact (d.mate W).neg_mem ((d.mate W).smul_mem _ hd))
  refine ⟨w,hw,G.ext ?_ ?_⟩
  · apply t.injective
    change t (t.symm (x*y).v) = _
    rw [t.apply_symm_apply,v_mul,v_mul,v_z,t_z,zero_smul,map_zero,add_zero,v_mul]
    change _ = t (C.soc w + (t.symm x.v+t.symm y.v+
      C.soc (x.t • (a * C.top (t.symm y.v)))))
    simp only [map_add,AddEquiv.apply_symm_apply]
    have hs (z) : t (C.soc z) = C.soc (S z) := d.lift_soc W z
    have ht : S (C.top (t.symm y.v)) = C.top y.v := by
      change d.S W _ = _
      rw [← d.lift_top]
      exact congrArg C.top (t.apply_symm_apply _)
    rw [hs,hs,map_smul S,show S w = _ from S.apply_symm_apply _]
    unfold D
    rw [ht,smul_sub,map_neg,map_sub]
    abel
  · change x.t+y.t = 0+(x.t+y.t)
    rw [zero_add]

variable (ha : a ≠ 0)

def hom (ha : a ≠ 0) (N : Kernel (G C a)) :
    let _ := N.2.1
    G C b →* G C a ⧸ N.val := by
  let _ := N.2.1
  let f := QuotientGroup.mk' N.val
  refine {
    toFun := fun x => f (d.back C (bottom N.val) x)
    map_one' := ?_
    map_mul' := ?_ }
  · rw [show d.back C (bottom N.val) 1 = 1 from G.ext (map_zero _) rfl,map_one]
  · intro x y
    obtain ⟨w,hw,he⟩ := d.defect_in N.val (bottom_ne ha N) x y
    rw [he,map_mul,map_mul,show f (z C a w) = 1 from QuotientGroup.eq_one_iff _ |>.mpr hw,one_mul]

def push (ha : a ≠ 0) (N : Kernel (G C a)) : Kernel (G C b) := by
  let _ := N.2.1
  refine ⟨(d.hom ha N).ker,inferInstance,?_⟩
  intro h
  apply N.2.2
  apply bot_unique
  intro x hx
  obtain ⟨y,rfl⟩ := (d.back C (bottom N.val)).surjective x
  have he : y ∈ (d.hom ha N).ker := (QuotientGroup.eq_one_iff _).mpr hx
  rw [h,Subgroup.mem_bot] at he
  subst y
  exact G.ext (map_zero _) rfl

lemma mem_push (ha : a ≠ 0) (N : Kernel (G C a)) (x : G C b) :
    x ∈ (d.push ha N).val ↔ d.back C (bottom N.val) x ∈ N.val := by
  let _ := N.2.1
  exact QuotientGroup.eq_one_iff _

lemma push_bottom (ha : a ≠ 0) (N : Kernel (G C a)) :
    bottom (d.push ha N).val = d.mate (bottom N.val) := by
  ext x
  obtain ⟨y,rfl⟩ := (d.S (bottom N.val)).surjective x
  rw [← d.mem]
  change z C b _ ∈ (d.push ha N).val ↔ z C a y ∈ N.val
  rw [mem_push]
  have e : d.back C (bottom N.val) (z C b (d.S (bottom N.val) y)) = z C a y :=
    G.ext ((d.lift C _).symm_apply_eq.mpr (d.lift_soc _ _).symm) rfl
  rw [e]

lemma inj_push (ha : a ≠ 0) (C : Frame p K) :
    Function.Injective (d.push (C := C) ha) := by
  intro N M h
  have he := d.inj ((d.push_bottom ha N).symm.trans
    ((congrArg (fun x => bottom x.val) h).trans (d.push_bottom ha M)))
  apply Subtype.ext
  ext x
  obtain ⟨y,rfl⟩ := (d.back C (bottom N.val)).surjective x
  exact (d.mem_push ha N y).symm.trans (by rw [h,mem_push,he])

lemma quotient_matching (ha : a ≠ 0) (hb : b ≠ 0)
    (C : Frame p K) (d : DualMatch (ZMod p) a b) (d' : DualMatch (ZMod p) b a) :
    QuotMatching (G C a) (G C b) := by
  have hi := d.inj_push ha C
  have hj := d'.inj_push hb C
  have : Finite (Subgroup (G C a)) := Finite.of_injective _ SetLike.coe_injective
  have : Finite (Subgroup (G C b)) := Finite.of_injective _ SetLike.coe_injective
  let e := Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi,le_antisymm (Nat.card_le_card_of_injective _ hi) (Nat.card_le_card_of_injective _ hj)⟩)
  refine ⟨e,fun N => ?_⟩
  have hn := N.2.1
  have hs : Function.Surjective (d.hom ha N) :=
    QuotientGroup.mk_surjective.comp (d.back C (bottom N.val)).surjective
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective (d.hom ha N) hs).symm⟩

end DualMatch
end TwoProfiles.Siblings
