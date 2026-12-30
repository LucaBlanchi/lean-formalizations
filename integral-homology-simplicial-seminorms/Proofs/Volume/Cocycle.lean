module
public import Proofs.Volume.Cross

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

variable {a b c d e : Point}

def cob (a b c d e : Point) :=
  V b c d e - V a c d e + V a b d e - V a b c e + V a b c d

lemma notunit (h : det a d ≠ 0) (k : det b c ≠ 0) (p : det a b ≠ 0) (q : det c d ≠ 0) :
    cr a b c d ≠ 1 :=
  Ne.symm (sub_ne_zero.mp ((cross_diff h k).symm ▸
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero p q)) (mul_ne_zero h k)))

lemma distinct (ab : det a b ≠ 0) (ac : det a c ≠ 0) (ad : det a d ≠ 0)
    (ae : det a e ≠ 0) (bc : det b c ≠ 0) (bd : det b d ≠ 0)
    (be : det b e ≠ 0) (cd : det c d ≠ 0) (ce : det c e ≠ 0) (de : det d e ≠ 0) :
    cob a b c d e = 0 := by
  let x := cr a b c d
  let y := cr a b c e
  have hx : x ≠ 0 := div_ne_zero (mul_ne_zero ac bd) (mul_ne_zero ad bc)
  have hy : y ≠ 0 := div_ne_zero (mul_ne_zero ac be) (mul_ne_zero ae bc)
  have e₁ : y/x = cr a b d e := by unfold y x cr;field_simp
  have e₂ : (1-x)/(1-y) = (cr a c d e)⁻¹ := by
    unfold x y
    rw [cross_diff ad bc,cross_diff ae bc,cr,inv_div]
    field_simp
  have e₃ : (y*(1-x))/(x*(1-y)) = (cr b c d e)⁻¹ := by
    unfold x y
    rw [cross_diff ad bc,cross_diff ae bc,cr,cr,cr,inv_div]
    field_simp
  have hn : x ≠ y := by
    intro h
    apply notunit ae bd ab de
    rw [← e₁,h,div_self hy]
  have h := five_zero hx hy (notunit ad bc ab cd) (notunit ae bc ab ce) hn
  rw [five,e₁,e₂,e₃,dinv,dinv] at h
  unfold cob V
  change _ - _ + _ - D y + D x = _
  linarith

lemma sib₁ (a b c d e : Point) : cob b a c d e = -cob a b c d e := by
  rw [cob,cob,flip₁ a b,flip₁ a b,flip₁ a b];ring
lemma sib₂ (a b c d e : Point) : cob a c b d e = -cob a b c d e := by
  rw [cob,cob,flip₁ b c,flip₂ a b c,flip₂ a b c];ring
lemma sib₃ (a b c d e : Point) : cob a b d c e = -cob a b c d e := by
  rw [cob,cob,flip₂ b c d,flip₂ a c d,flip₃ a b c d];ring
lemma sib₄ (a b c d e : Point) : cob a b c e d = -cob a b c d e := by
  rw [cob,cob,flip₃ b c d e,flip₃ a c d e,flip₃ a b d e];ring

end ZeroSeminorm.Vol
