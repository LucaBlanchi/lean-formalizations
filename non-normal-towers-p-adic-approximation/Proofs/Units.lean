module

public import Proofs.Limits

@[expose] public noncomputable section

namespace NonNormalTower

open Filter Topology

variable {p n : ℕ} [hp : Fact p.Prime]

def limitPart (p : ℕ) [Fact p.Prime] (b : Bool) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun n => (unitPart p b n : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (by
      intro i
      rw [← Nat.cast_pow]
      exact Nat.modEq_iff_dvd.mp (((unit_step p b i).of_dvd
        (pow_dvd_pow p (by unfold depth loss; split <;> omega : i ≤ depth p+i-loss p))).symm)))

lemma limit_residue (p : ℕ) [Fact p.Prime] (b : Bool) (n : ℕ) :
    PadicInt.toZModPow n (limitPart p b) = (unitPart p b n : ZMod (p^n)) := by
  rw [limitPart, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub, Int.cast_natCast]
  intro i
  rw [← Nat.cast_pow]
  exact Nat.modEq_iff_dvd.mp (((unit_step p b i).of_dvd
    (pow_dvd_pow p (by unfold depth loss; split <;> omega : i ≤ depth p+i-loss p))).symm)

lemma limit_tendsto (p : ℕ) [Fact p.Prime] (b : Bool) :
    Tendsto (fun n => (unitPart p b n : ℤ_[p])) atTop (𝓝 (limitPart p b)) := by
  apply reaches
  intro i
  rw [limit_residue, map_natCast, ZMod.natCast_eq_natCast_iff]
  apply (unit_step p b i).symm.of_dvd
  apply pow_dvd_pow
  unfold depth loss; split <;> omega

def powers (p : ℕ) [Fact p.Prime] (a b : ℕ) : ℤ_[p] :=
  limitPart p false^a * (if p = 2 then limitPart p true^b else 1)

lemma powers_cast (p : ℕ) [Fact p.Prime] (a b n : ℕ) :
    PadicInt.toZModPow n (powers p a b) =
      (combine p (unitPart p false n^a) (unitPart p true n^b) : ZMod (p^n)) := by
  unfold powers combine
  split <;> simp [*, limit_residue]

theorem density_proof (p : ℕ) [Fact p.Prime] :
    (∀ b, Tendsto (fun n => (unitPart p b n : ℤ_[p])) atTop (𝓝 (limitPart p b))) ∧
    closure (Set.range fun a : ℕ × ℕ => powers p a.1 a.2) = {y | PrincipalUnit y} := by
  refine ⟨limit_tendsto p, Set.ext fun y => ?_⟩
  rw [Metric.mem_closure_range_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h ((p:ℝ)^(-(1:ℤ))) (by exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    rw [principal_iff, (precision_iff 1 y _).mpr ha.le, powers_cast, map_one,
      ← Nat.cast_one (R := ZMod (p^1)), ZMod.natCast_eq_natCast_iff, pow_one]
    exact combine_principal (by simpa only [one_pow] using (principal p false 1).pow a.1)
      (by simpa only [one_pow] using (principal p true 1).pow a.2)
  · intro hy ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨a, b, hab⟩ := generate p n n (principal_val hy (Nat.succ_pos n)) n
    refine ⟨(a,b), lt_of_le_of_lt ((precision_iff n _ _).mp ?_) hn⟩
    rw [powers_cast]
    rw [← ZMod.natCast_eq_natCast_iff] at hab
    rw [hab, ← ZMod.cast_eq_val, PadicInt.cast_toZModPow _ _ n.le_succ]

end NonNormalTower
