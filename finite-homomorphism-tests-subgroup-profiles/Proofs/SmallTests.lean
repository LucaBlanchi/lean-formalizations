module

public import Proofs.QuotientMatch
public import Proofs.SubgroupMatch
public import Proofs.HomCount

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Classical Tests
variable {X Y T : Type} [Group X] [Group Y] [Group T]

def imageOf (h : ¬Nat.card X ∣ Nat.card T) (f : T →* X) : ProperSub X :=
  ⟨f.range,fun he => h (by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
      (MonoidHom.range_eq_top.mp he)).toEquiv]
    exact f.ker.card_quotient_dvd_card)⟩

def kernelOf (h : ¬Nat.card X ∣ Nat.card T) (f : X →* T) : Kernel X :=
  ⟨f.ker,inferInstance,fun he => h (by
    rw [Nat.card_congr (MulEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ hxy => (MonoidHom.ker_eq_bot_iff f |>.mp he) (congrArg Subtype.val hxy),
       f.rangeRestrict_surjective⟩).toEquiv]
    exact f.range.card_subgroup_dvd_card)⟩

lemma image_count (h : ¬Nat.card X ∣ Nat.card T) (J : ProperSub X) :
    Nat.card {f : T →* X // imageOf h f = J} =
      Nat.card {f : T →* J.val // Function.Surjective f} := by
  apply Nat.card_congr
  let g (f : {f : T →* X // imageOf h f = J}) : T →* J.val :=
    f.val.codRestrict _ (fun x => by
      rw [← show f.val.range = J.val from congrArg Subtype.val f.property]
      exact ⟨x,rfl⟩)
  refine {
    toFun f := ⟨g f,fun y => ?_⟩
    invFun f := ⟨J.val.subtype.comp f.val,Subtype.ext ?_⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  · have hy : y.val ∈ f.val.range := by
      rw [show f.val.range = J.val from congrArg Subtype.val f.property]
      exact y.property
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,Subtype.ext hx⟩
  · change (J.val.subtype.comp f.val).range = J.val
    ext x
    refine ⟨by rintro ⟨t,rfl⟩; exact (f.val t).property,fun hx => ?_⟩
    obtain ⟨t,ht⟩ := f.property ⟨x,hx⟩
    exact ⟨t,congrArg Subtype.val ht⟩

lemma kernel_count (h : ¬Nat.card X ∣ Nat.card T) (N : Kernel X) :
    let _hN : N.val.Normal := N.property.1
    Nat.card {f : X →* T // kernelOf h f = N} =
      Nat.card {f : X ⧸ N.val →* T // Function.Injective f} := by
  let _ := N.property.1
  let g (f : {f : X →* T // kernelOf h f = N}) : X ⧸ N.val →* T :=
    QuotientGroup.lift N.val f.val (le_of_eq (show f.val.ker = N.val from
      congrArg Subtype.val f.property).symm)
  apply Nat.card_congr
  refine {
    toFun f := ⟨g f,?_⟩
    invFun f := ⟨f.val.comp (QuotientGroup.mk' N.val),Subtype.ext ?_⟩
    left_inv _ := rfl
    right_inv f := ?_ }
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    rw [Subgroup.mem_bot,QuotientGroup.eq_one_iff,
      ← show f.val.ker = N.val from congrArg Subtype.val f.property]
    exact hx
  · change (f.val.comp (QuotientGroup.mk' N.val)).ker = N.val
    ext x
    change f.val (QuotientGroup.mk x) = 1 ↔ _
    rw [← f.val.map_one,f.property.eq_iff,QuotientGroup.eq_one_iff]
  · apply Subtype.ext
    apply MonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

variable [Finite X] [Finite Y] [Finite T]

lemma SubMatching.left (m : SubMatching X Y) (hx : ¬Nat.card X ∣ Nat.card T)
    (hy : ¬Nat.card Y ∣ Nat.card T) : hL X T = hL Y T := by
  obtain ⟨e,he,_⟩ := m
  let _ := Fintype.ofFinite (ProperSub X)
  let _ := Fintype.ofFinite (ProperSub Y)
  rw [hL,hL,card_sum (imageOf hx),card_sum (imageOf hy)]
  refine Fintype.sum_equiv e _ _ fun H => ?_
  rw [image_count,image_count]
  obtain ⟨i⟩ := he H
  exact Nat.card_congr {
    toFun f := ⟨i.toMonoidHom.comp f.val,i.surjective.comp f.property⟩
    invFun f := ⟨i.symm.toMonoidHom.comp f.val,i.symm.surjective.comp f.property⟩
    left_inv f := Subtype.ext (MonoidHom.ext fun x => i.symm_apply_apply _)
    right_inv f := Subtype.ext (MonoidHom.ext fun x => i.apply_symm_apply _) }

lemma QuotMatching.right (m : QuotMatching X Y) (hx : ¬Nat.card X ∣ Nat.card T)
    (hy : ¬Nat.card Y ∣ Nat.card T) : hR X T = hR Y T := by
  obtain ⟨e,he⟩ := m
  let _ := Fintype.ofFinite (Kernel X)
  let _ := Fintype.ofFinite (Kernel Y)
  rw [hR,hR,card_sum (kernelOf hx),card_sum (kernelOf hy)]
  refine Fintype.sum_equiv e _ _ fun N => ?_
  rw [kernel_count,kernel_count]
  let _ := N.property.1
  let _ := (e N).property.1
  obtain ⟨i⟩ := he N
  exact Nat.card_congr {
    toFun f := ⟨f.val.comp i.symm.toMonoidHom,f.property.comp i.symm.injective⟩
    invFun f := ⟨f.val.comp i.toMonoidHom,f.property.comp i.injective⟩
    left_inv f := Subtype.ext (MonoidHom.ext fun x => congrArg f.val (i.symm_apply_apply x))
    right_inv f := Subtype.ext (MonoidHom.ext fun x => congrArg f.val (i.apply_symm_apply x)) }

end TwoProfiles.Siblings
