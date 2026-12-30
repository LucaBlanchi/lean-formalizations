module

public import Proofs.Turn
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical

def base := atPt 0 ⊥
def height (x : Lift) := (ofLex (run x base)).1

lemma floor_shift (n : ℤ) (x : Lift) : height (z n * x) = n + height x := rfl
lemma shift_height (x : Lift) (n : ℤ) : height (x * z n) = n + height x := by
  rw [central,floor_shift]

lemma near (x y : Lift) : height x + height y ≤ height (x*y) ∧
    height (x*y) ≤ height x + height y + 1 := by
  have he : shift (height y) base ≤ run y base := by
    apply Prod.Lex.le_iff.mpr
    exact .inr ⟨by simp [shift,base,atPt,height],bot_le⟩
  have hf : run y base < shift (height y + 1) base := by
    apply Prod.Lex.lt_iff.mpr
    exact .inl (by simp [shift,base,atPt,height])
  have ha := (mono x).monotone he
  have hb := mono x hf
  rw [commutes,Prod.Lex.le_iff'] at ha
  rw [commutes,Prod.Lex.lt_iff'] at hb
  change height y + height x ≤ height (x*y) ∧ _ at ha
  change height (x*y) ≤ height y + 1 + height x ∧ _ at hb
  omega

def translations : Subgroup Lift where
  carrier := Set.range z
  one_mem' := ⟨0,z_zero⟩
  mul_mem' := by rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩; exact ⟨_,(z_sum n m).symm⟩
  inv_mem' := by rintro _ ⟨n,rfl⟩; exact ⟨_,(z_inv n).symm⟩

instance : translations.Normal where
  conj_mem := by rintro _ ⟨n,rfl⟩ g; exact ⟨n,by rw [central,mul_inv_cancel_right]⟩

abbrev Circle := Lift ⧸ translations

def project : Lift →* Circle := QuotientGroup.mk' translations

lemma proj_z (n : ℤ) : project (z n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨n,rfl⟩

lemma translate {x y : Lift} (he : project x = project y) : ∃ n, y = x*z n := by
  obtain ⟨n,hn⟩ := (show x⁻¹*y ∈ translations from QuotientGroup.eq.mp he)
  exact ⟨n,by rw [hn,mul_inv_cancel_left]⟩

def sec (x : Circle) : Lift := Quotient.out x

lemma proj_sec (x : Circle) : project (sec x) = x := Quotient.out_eq _

def coc (x y : Circle) : ℝ := height (sec x * sec y) - (height (sec x) : ℝ) - height (sec y)

lemma formula (x y : Lift) : coc (project x) (project y) =
    height (x*y) - (height x : ℝ) - height y := by
  obtain ⟨n,hn⟩ := translate (proj_sec (project x)).symm
  obtain ⟨m,hm⟩ := translate (proj_sec (project y)).symm
  unfold coc
  rw [hn,hm,mul_assoc,← mul_assoc (z n),← central,mul_assoc,← mul_assoc x,z_sum,
    shift_height,shift_height,shift_height]
  push_cast
  ring

end ProfiniteFibres.Euler
