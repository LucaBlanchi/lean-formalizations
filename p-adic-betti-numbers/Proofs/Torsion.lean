module

public import Proofs.MatrixPower

@[expose] public noncomputable section

namespace PadicBetti.Power.Congruence

open Matrix

variable {p : ℕ} [hp : Fact p.Prime]

lemma advance_iff {k : ℕ} {g : Two ℤ_[p]} (hk : 2 ≤ k) (h : proj p k g = 1) :
    proj p (k+1) (g^p) = 1 ∧ (proj p (k+2) (g^p) = 1 → proj p (k+1) g = 1) := by
  obtain ⟨A,hA⟩ := (congruent k g).mp h
  obtain ⟨B,hB⟩ := advance hk hA
  constructor
  · apply (congruent _ _).mpr
    exact ⟨A + (p:ℤ_[p]) • B,by rw [hB,smul_add,smul_smul,← pow_succ,add_assoc]⟩
  intro hi
  obtain ⟨C,hC⟩ := (congruent _ _).mp hi
  have E : (p:ℤ_[p])^(k+1) • A = (p:ℤ_[p])^(k+2) • (C-B) := by
    rw [smul_sub,eq_sub_iff_add_eq]
    exact add_left_cancel (by rw [← add_assoc,← hB,hC] : (1:Mat p) + _ = 1 + _)
  have he : A = (p:ℤ_[p]) • (C-B) := by
    apply smul_right_injective (Mat p) (pow_ne_zero (k+1) (show (p:ℤ_[p]) ≠ 0 by exact_mod_cast hp.out.ne_zero))
    dsimp only; rw [E,smul_smul,← pow_succ]
  exact (congruent _ _).mpr ⟨C-B,by rw [hA,he,smul_smul,← pow_succ]⟩

lemma prime_power (g : P p) (n : ℕ) : red p n g ^ (p^n) = 1 := by
  rw [← map_pow]
  apply Subtype.ext
  change proj p n (g.val^(p^n)) = 1
  induction n with
  | zero => rw [show g.val ^ (p^0) = g.val by simp]; exact deep _ _ (by decide)
  | succ n ih =>
    by_cases h : 2 ≤ n
    · rw [show g.val^(p^(n+1)) = (g.val^(p^n))^p by rw [pow_succ,pow_mul]]
      exact (advance_iff h ih).1
    rw [map_pow,deep _ _ (by omega),one_pow]

lemma pgroup (n : ℕ) : IsPGroup p (R p n) := by
  intro x
  obtain ⟨g,rfl⟩ := (raw p n).rangeRestrict_surjective x
  exact ⟨n,prime_power g n⟩

lemma root (g : P p) (h : g^p=1) : g=1 := by
  apply injective_levels
  intro n
  apply Subtype.ext
  change proj p n g.val = proj p n 1
  rw [map_one]
  induction n with
  | zero => exact deep _ _ (by decide)
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · apply (advance_iff hn ih).2
      have hh : g.val^p=1 := congrArg Subtype.val h
      rw [hh,map_one]
    exact deep _ _ (by omega)

lemma root_pow (g : P p) (n : ℕ) (h : g^(p^n)=1) : g=1 := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ,pow_mul] at h; exact ih (root _ h)

lemma torsionfree (g : P p) (k : ℕ) (hk : 0 < k) (h : g^k=1) : g=1 := by
  let t := multiplicity p k
  apply root_pow g t
  apply injective_levels
  intro n
  have e : orderOf (red p n g) ∣ k := orderOf_dvd_of_pow_eq_one (by rw [← map_pow,h,map_one])
  obtain ⟨m,hm⟩ := (IsPGroup.iff_orderOf.mp (pgroup (p:=p) n)) (red p n g)
  rw [hm,pow_dvd_iff_le_emultiplicity,
    (Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,hk⟩).emultiplicity_eq_multiplicity] at e
  rw [map_pow,map_one]
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hm]
  exact pow_dvd_pow _ (by exact_mod_cast e)

end PadicBetti.Power.Congruence
