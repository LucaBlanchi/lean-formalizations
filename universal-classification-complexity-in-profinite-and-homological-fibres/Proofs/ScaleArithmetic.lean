module

public import Proofs.Scale

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {d : Torus →* MulAut A}

def positive (a b : ℕ) : Torus := first ^ a * second ^ b

def top (t : Torus) := 2 ^ t.1.toAdd.toNat * odd ^ t.2.toAdd.toNat
def bot (t : Torus) := 2 ^ (-t.1.toAdd).toNat * odd ^ (-t.2.toAdd).toNat

lemma top_pos (t : Torus) : 0 < top t := by unfold top odd; positivity
lemma bot_pos (t : Torus) : 0 < bot t := by unfold bot odd; positivity

lemma parts (t : Torus) :
    positive (-t.1.toAdd).toNat (-t.2.toAdd).toNat * t =
    positive t.1.toAdd.toNat t.2.toAdd.toNat := by
  ext <;> simp [positive,first,second] <;> omega

lemma pow_apply {b : MulAut A} {m : ℕ} (h : ∀ a, b a = a ^ m)
    (n : ℕ) (a : A) : (b ^ n) a = a ^ (m ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' b,MulAut.mul_apply,h,ih,← pow_mul,pow_succ]

lemma positive_apply (hd : Scales d) (i j : ℕ) (a : A) :
    d (positive i j) a = a ^ (2 ^ i * odd ^ j) := by
  rw [positive,mul_comm (first ^ i), map_mul,map_pow,map_pow,MulAut.mul_apply,pow_apply hd.2,
    pow_apply hd.1,← pow_mul]

lemma ratio (hd : Scales d) (t : Torus) (a : A) : (d t a) ^ bot t = a ^ top t := by
  rw [bot,top,← positive_apply hd,← MulAut.mul_apply,← map_mul,parts,positive_apply hd]

lemma distinct {i j k l : ℕ} (h : 2 ^ i * odd ^ j = 2 ^ k * odd ^ l) : i = k ∧ j = l := by
  have hc : Nat.Coprime 2 odd := by decide
  have he : 2 ^ i = 2 ^ k := Nat.dvd_antisymm
    ((hc.pow i l).dvd_of_dvd_mul_right (h ▸ dvd_mul_right _ _))
    ((hc.pow k j).dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right _ _))
  rw [he] at h
  exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) he,
    Nat.pow_right_injective (by decide : 2 ≤ odd) (Nat.eq_of_mul_eq_mul_left (by positivity) h)⟩

lemma scalar_one (t : Torus) (h : top t = bot t) : t = 1 := by
  unfold top bot at h
  obtain ⟨h₁,h₂⟩ := distinct h
  have hz (v : ℤ) (hv : v.toNat = (-v).toNat) : v = 0 := by omega
  exact Prod.ext (Multiplicative.toAdd.injective (hz _ h₁)) (Multiplicative.toAdd.injective (hz _ h₂))

lemma scalar_fixed [IsMulTorsionFree A] (hd : Scales d) {t : Torus}
    {a : A} (ha : a ≠ 1) (h : d t a = a) : t = 1 := by
  have he := ratio hd t a
  rw [h] at he
  apply scalar_one
  have hl (m n : ℕ) (e : a ^ m = a ^ n) : n ≤ m := by
    by_contra! h'
    have h₁ : a ^ (n-m) = 1 := by
      apply mul_left_cancel (a := a ^ m)
      rw [← pow_add,Nat.add_sub_of_le h'.le,mul_one,e]
    exact ha (pow_left_injective (Nat.sub_pos_of_lt h').ne' (h₁.trans (one_pow _).symm))
  exact le_antisymm (hl _ _ he) (hl _ _ he.symm)

end ProfiniteFibres.Dilation
