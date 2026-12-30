module

public import Proofs.Arrangement
public import Proofs.Frattini

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

variable {W V : Submodule (ZMod p) K}
open G

def SubMatching (X Y : Type) [Group X] [Group Y] :=
  ∃ e : ProperSub X ≃ ProperSub Y,
    (∀ H, Nonempty (H.val ≃* (e H).val)) ∧
    (∀ H J, Conjugate H.val J.val ↔ Conjugate (e H).val (e J).val) ∧
    (∀ H, H.val = frattini X ↔ (e H).val = frattini Y) ∧
    (∀ H n, H.val = Subgroup.upperCentralSeries X n ↔
      (e H).val = Subgroup.upperCentralSeries Y n) ∧
    ∀ H n, H.val = (⊤ : Subgroup X).lowerCentralSeries n ↔
      (e H).val = (⊤ : Subgroup Y).lowerCentralSeries n

namespace Arrangement
variable (R : Arrangement C a b)

lemma push_right (H : ProperSub (G C b)) : R.act (R.symm.act H) = H := by
  have inv : Function.LeftInverse R.symm.act R.act := R.push_inv
  have inj : Function.Injective R.symm.act :=
    Function.LeftInverse.injective (show Function.LeftInverse R.symm.symm.act R.symm.act
      from R.symm.push_inv)
  exact inj (inv _)

def perm : ProperSub (G C a) ≃ ProperSub (G C b) :=
  ⟨R.act,R.symm.act,R.push_inv,R.push_right⟩

lemma push_iso (H : ProperSub (G C a)) : Nonempty (H.val ≃* (R.act H).val) := by
  change Nonempty (H.val ≃* R.push H)
  unfold push
  by_cases h : horizontal H.val ≠ ⊤
  · rw [dite_eq_left h]
    exact ⟨Transport.iso ..⟩
  · rw [dite_eq_right h,proper_full H.2 (not_ne_iff.mp h)]
    exact ⟨(v_equiv C a).symm.trans (v_equiv C b)⟩

lemma preserves (hb : b ≠ 0) {H J : ProperSub (G C a)}
    (e : Conjugate H.val J.val) : Conjugate (R.act H).val (R.act J).val := by
  have ht := e.horizontal_eq
  change Conjugate (R.push H) (R.push J)
  by_cases hn : horizontal J.val ≠ ⊤
  · let i : Proper (ZMod p) K := ⟨_,hn⟩
    rw [R.push_eq H i ht,R.push_eq J i rfl]
    exact (R.d i).mapped_conjugate hb ht rfl e
  have h : ¬horizontal H.val ≠ ⊤ := by rwa [ht]
  rw [push,push,dite_eq_right h,dite_eq_right hn]
  exact ⟨1,fun y => by simp⟩

lemma preserves_bot (H : ProperSub (G C a)) (h : H.val = ⊥) : (R.act H).val = ⊥ := by
  change R.push H = _
  have hh : horizontal H.val = ⊥ := by rw [h,horizontal_bot]
  let i : Proper (ZMod p) K := ⟨⊥,bot_ne_top⟩
  rw [R.push_eq H i hh]
  obtain ⟨H,hH⟩ := H
  change H = ⊥ at h
  subst H
  exact (R.d i).mapped_bot _

lemma preserves_z (H : ProperSub (G C a)) (h : H.val = Z C a) :
    (R.act H).val = Z C b := by
  change R.push H = _
  have hh : horizontal H.val = ⊥ := by rw [h,horizontal_z]
  let i : Proper (ZMod p) K := ⟨⊥,bot_ne_top⟩
  rw [R.push_eq H i hh]
  obtain ⟨H,hH⟩ := H
  change H = Z C a at h
  subst H
  exact (R.d i).mapped_z _

theorem subgroup_match (ha : a ≠ 0) (hb : b ≠ 0) (R : Arrangement C a b) :
    SubMatching (G C a) (G C b) := by
  have zero (H : ProperSub (G C a)) : H.val = ⊥ ↔ (R.act H).val = ⊥ :=
    ⟨R.preserves_bot H,fun h => by
      simpa only [R.push_inv] using R.symm.preserves_bot (R.act H) h⟩
  have cent (H : ProperSub (G C a)) : H.val = Z C a ↔ (R.act H).val = Z C b :=
    ⟨R.preserves_z H,fun h => by
      simpa only [R.push_inv] using R.symm.preserves_z (R.act H) h⟩
  have top (H : ProperSub (G C a)) : H.val = ⊤ ↔ (R.act H).val = ⊤ :=
    iff_of_false H.2 (R.act H).2
  refine ⟨R.perm,R.push_iso,?_,?_,?_,?_⟩
  · intro H J
    refine ⟨R.preserves hb,fun h => ?_⟩
    simpa only [R.push_inv] using R.symm.preserves ha (H := R.act H) (J := R.act J) h
  · intro H
    rw [frattini_eq,frattini_eq]
    exact cent H
  · intro H n
    match n with
    | 0 => exact zero H
    | 1 =>
      rw [Subgroup.upperCentralSeries_one,Subgroup.upperCentralSeries_one,center ha,center hb]
      exact cent H
    | k+2 =>
      rw [Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
        (show Group.nilpotencyClass (G C a) ≤ k+2 by rw [class_two ha]; omega),
        Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr
        (show Group.nilpotencyClass (G C b) ≤ k+2 by rw [class_two hb]; omega)]
      exact top H
  · intro H n
    match n with
    | 0 => exact top H
    | 1 =>
      rw [Subgroup.top_lowerCentralSeries_one,Subgroup.top_lowerCentralSeries_one,
        comm_eq ha,comm_eq hb]
      exact cent H
    | k+2 =>
      rw [Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
        (show Group.nilpotencyClass (G C a) ≤ k+2 by rw [class_two ha]; omega),
        Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
        (show Group.nilpotencyClass (G C b) ≤ k+2 by rw [class_two hb]; omega)]
      exact zero H

end Arrangement
end TwoProfiles.Siblings
