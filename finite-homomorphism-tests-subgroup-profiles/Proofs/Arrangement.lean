module

public import Proofs.Conjugacy

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}

variable {W V : Submodule (ZMod p) K}
open G

abbrev ProperSub (X : Type) [Group X] := {H : Subgroup X // H ≠ ⊤}

lemma G.V_ne_top (C : Frame p K) (a : K) : G.V C a ≠ ⊤ := by
  intro h
  have he : pivot C a 0 ∈ G.V C a := h.symm ▸ Subgroup.mem_top _
  exact one_ne_zero (memV.mp he)

lemma G.full_v (C : Frame p K) (a : K) : horizontal (G.V C a) = ⊤ :=
  (full_horizontal _).mpr le_rfl

def G.v_equiv (C : Frame p K) (a : K) : Multiplicative C.V ≃* G.V C a where
  toFun x := ⟨inc C a x.toAdd,rfl⟩
  invFun x := Multiplicative.ofAdd x.val.v
  left_inv _ := rfl
  right_inv x := Subtype.ext (eq_inc (memV.mp x.2)).symm
  map_mul' x y := Subtype.ext (inc_mul x.toAdd y.toAdd).symm

structure Arrangement (C : Frame p K) (a b : K) where
  e : Proper (ZMod p) K ≃ Proper (ZMod p) K
  d : ∀ i, Transport C a b i.val (e i).val

namespace Arrangement

variable (R : Arrangement C a b)

def symm : Arrangement C b a where
  e := R.e.symm
  d j := (congrArg Subtype.val (R.e.apply_symm_apply j)) ▸ (R.d (R.e.symm j)).symm

lemma symm_apply (i j) (he : R.e.symm j = i) (H : Subgroup (G C b))
    (h : horizontal H = j.val) :
    (R.symm.d j).mapped H h = (R.d i).symm.mapped H
      (h.trans (congrArg Subtype.val (by rw [← he,R.e.apply_symm_apply]))) := by
  subst i
  let d := (R.d (R.e.symm j)).symm
  have aux {W V V' : Submodule (ZMod p) K} (eq : V = V')
      (t : Transport C b a V W) (h : horizontal H = V') :
      (eq ▸ t : Transport C b a V' W).mapped H h = t.mapped H (h.trans eq.symm) := by
    subst V'
    rfl
  exact aux (congrArg Subtype.val (R.e.apply_symm_apply j)) d h

def push (H : ProperSub (G C a)) : Subgroup (G C b) :=
  if h : horizontal H.val ≠ ⊤ then
    (R.d ⟨_,h⟩).mapped H.val rfl
  else G.V C b

lemma push_eq (H : ProperSub (G C a)) (i) (h : horizontal H.val = i.val) :
    R.push H = (R.d i).mapped H.val h := by
  have hn := ne_of_eq_of_ne h i.2
  rw [push,dite_eq_left hn]
  have e : (⟨horizontal H.val,hn⟩ : Proper (ZMod p) K) = i := Subtype.ext h
  subst i
  rfl

lemma push_proper (H : ProperSub (G C a)) : R.push H ≠ ⊤ := by
  unfold push
  split
  · rename_i h
    intro he
    have e := (R.d ⟨_,h⟩).mapped_horizontal H.val rfl
    rw [he,(full_horizontal _).mpr le_top] at e
    exact (R.e ⟨_,h⟩).2 e.symm
  exact V_ne_top _ _

def act (H : ProperSub (G C a)) : ProperSub (G C b) := ⟨R.push H,R.push_proper H⟩

lemma push_inv (H : ProperSub (G C a)) : R.symm.act (R.act H) = H := by
  apply Subtype.ext
  change R.symm.push (R.act H) = H.val
  by_cases hn : horizontal H.val ≠ ⊤
  · let i : Proper (ZMod p) K := ⟨_,hn⟩
    have ht : horizontal (R.act H).val = (R.e i).val := by
      change horizontal (R.push H) = _
      rw [R.push_eq H i rfl]
      exact (R.d i).mapped_horizontal _ _
    rw [R.symm.push_eq _ (R.e i) ht,R.symm_apply i (R.e i) (R.e.symm_apply_apply i)]
    have he : (R.act H).val = (R.d i).mapped H.val rfl := R.push_eq H i rfl
    generalize (R.act H).val = J at ht he ⊢
    subst J
    exact (R.d i).mapped_symm H.val rfl
  have hv := proper_full H.2 (not_ne_iff.mp hn)
  have he : (R.act H).val = G.V C b := by
    change R.push H = _
    rw [push,dite_eq_right hn]
  have htop : horizontal (R.act H).val = ⊤ := by rw [he,full_v]
  rw [push,dite_eq_right (not_not.mpr htop),hv]

end Arrangement
end TwoProfiles.Siblings
