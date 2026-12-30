module
public import Proofs.Volume.Cocycle

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

variable {a b c d e : Point}

lemma degenerate (ha : a ≠ 0) (hb : b ≠ 0) (h : det a b = 0) : cob a b c d e = 0 := by
  rw [cob,prop_first ha hb h,zero₁ h,zero₁ h,zero₁ h];ring

lemma five_points (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    cob a b c d e = 0 := by
  by_cases ab : det a b = 0
  · exact degenerate ha hb ab
  by_cases ac : det a c = 0
  · rw [sib₂ a c b d e,degenerate ha hc ac];simp
  by_cases ad : det a d = 0
  · rw [sib₃ a b d c e,sib₂ a d b c e,degenerate ha hd ad];simp
  by_cases ae : det a e = 0
  · rw [sib₄ a b c e d,sib₃ a b e c d,sib₂ a e b c d,degenerate ha he ae];simp
  by_cases bc : det b c = 0
  · rw [sib₁ b a c d e,sib₂ b c a d e,degenerate hb hc bc];simp
  by_cases bd : det b d = 0
  · rw [sib₁ b a c d e,sib₃ b a d c e,sib₂ b d a c e,degenerate hb hd bd];simp
  by_cases be : det b e = 0
  · rw [sib₁ b a c d e,sib₄ b a c e d,sib₃ b a e c d,sib₂ b e a c d,degenerate hb he be];simp
  by_cases cd : det c d = 0
  · rw [sib₂ a c b d e,sib₁ c a b d e,sib₃ c a d b e,sib₂ c d a b e,degenerate hc hd cd];simp
  by_cases ce : det c e = 0
  · rw [sib₂ a c b d e,sib₁ c a b d e,sib₄ c a b e d,sib₃ c a e b d,sib₂ c e a b d,degenerate hc he ce];simp
  by_cases de : det d e = 0
  · rw [sib₃ a b d c e,sib₂ a d b c e,sib₁ d a b c e,sib₄ d a b e c,sib₃ d a e b c,sib₂ d e a b c,degenerate hd he de];simp
  exact distinct ab ac ad ae bc bd be cd ce de

end ZeroSeminorm.Vol
