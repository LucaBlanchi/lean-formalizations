module

public import Proofs.SharpStep
public import Proofs.Limits

@[expose] public noncomputable section

namespace NonNormalTower

open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

lemma sharp_id {k u : ℕ} (h : slope p ^ (p^k) = 1+p^(firstDepth p+k)*u) :
    sharpUnit p k = u := by
  rw [sharpUnit,h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]

lemma sharp_exact (p : ℕ) [Fact p.Prime] (k : ℕ) :
    slope p ^ (p^k) = 1+p^(firstDepth p+k)*sharpUnit p k ∧ sharpUnit p k ≡ 1 [MOD p] := by
  induction k with
  | zero =>
    have e : slope p ^ (p^0) = 1+p^(firstDepth p+0)*1 := by simp [slope]
    rw [sharp_id e]
    exact ⟨e,Nat.ModEq.refl _⟩
  | succ k ih =>
    obtain ⟨a,_,he⟩ := sharp_lift k _ ih.2
    have e : slope p ^ (p^(k+1)) = 1+p^(firstDepth p+(k+1))*(sharpUnit p k+p^(k+1)*a) := by
      rw [pow_succ p k,pow_mul,ih.1,he,Nat.add_assoc,pow_succ p k]
    rw [sharp_id e]
    exact ⟨e,(Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left
      (dvd_pow_self p (Nat.succ_ne_zero k)) _)).trans ih.2⟩

lemma sharp_diff (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    sharpUnit p (k+1) ≡ sharpUnit p k [MOD p^(k+1)] ∧
    ¬ sharpUnit p (k+1) ≡ sharpUnit p k [MOD p^(k+2)] := by
  obtain ⟨h,hh⟩ := sharp_exact p k
  obtain ⟨a,nd,he⟩ := sharp_lift k _ hh
  have e : slope p ^ (p^(k+1)) = 1+p^(firstDepth p+(k+1))*(sharpUnit p k+p^(k+1)*a) := by
    rw [pow_succ p k,pow_mul,h,he,Nat.add_assoc,pow_succ p k]
  rw [sharp_id e,Nat.add_modEq_left_iff,Nat.add_modEq_left_iff,pow_succ p (k+1)]
  exact ⟨dvd_mul_right _ _,fun h' => nd (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos _) h')⟩

theorem sharp_tor_proof (p : ℕ) [Fact p.Prime] :
    ∃ x : ℤ_[p], Tendsto (fun n => (sharpUnit p n : ℤ_[p])) atTop (𝓝 x) ∧
      ∀ d, (p:ℤ_[p])^(d+1) ∣ (sharpUnit p d : ℤ_[p])-x ∧
        ¬(p:ℤ_[p])^(d+2) ∣ (sharpUnit p d : ℤ_[p])-x := by
  let seq := fun n => (sharpUnit p n : ℤ)
  have dvd (i : ℕ) : (p:ℤ)^i ∣ seq (i+1)-seq i := by
    rw [←Nat.cast_pow]
    exact Nat.modEq_iff_dvd.mp (((sharp_diff p i).1.of_dvd (pow_dvd_pow _ (Nat.le_succ i))).symm)
  let x := PadicInt.ofIntSeq seq (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p dvd)
  have val (n : ℕ) : PadicInt.toZModPow n x = (sharpUnit p n : ZMod (p^n)) := by
    rw [show x = _ from rfl,PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ dvd]
    exact Int.cast_natCast _
  have test (d m : ℕ) : (p:ℤ_[p])^m ∣ (sharpUnit p d : ℤ_[p])-x ↔
      sharpUnit p d ≡ sharpUnit p m [MOD p^m] := by
    rw [←Ideal.mem_span_singleton,←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
      sub_eq_zero,val,map_natCast,ZMod.natCast_eq_natCast_iff]
  refine ⟨x,reaches (fun i => ?_),fun d => ?_⟩
  · rw [val,map_natCast,ZMod.natCast_eq_natCast_iff]
    exact (sharp_diff p i).1.symm
  · rw [test,test]
    exact ⟨(sharp_diff p d).1.symm,fun he =>
      (sharp_diff p d).2 (((sharp_diff p (d+1)).1.symm).trans he.symm)⟩

end NonNormalTower
