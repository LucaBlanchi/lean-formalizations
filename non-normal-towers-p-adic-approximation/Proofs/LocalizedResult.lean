module

public import Proofs.Retained
public import Mathlib.Algebra.Module.Torsion.Basic

/-! Compare the invariants with the paper's coefficients, including the
full module torsion submodule over ℤ[1/p]. -/
@[expose] public noncomputable section
attribute [local instance] NonNormalTower.productTopology
attribute [local instance] NonNormalTower.ringIdSurj

namespace NonNormalTower

open Classical Module Filter Topology
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (G p)}

lemma integral_annihilator {R : Type} [CommRing R] (S : Submonoid ℤ) [IsLocalization S R]
    (reg : S ≤ (ℤ)⁰) {B : Type} [AddCommGroup B] [Module R B] (x : B) :
    x ∈ Submodule.torsion R B ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  have := IsLocalization.isDomain_of_le_nonZeroDivisors R reg
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj S r.val
    change r.val * algebraMap ℤ R s.val = algebraMap ℤ R a at he
    have ha : a ≠ 0 := by
      intro hz
      rw [hz,map_zero] at he
      exact mul_ne_zero (nonZeroDivisors.coe_ne_zero r)
        (IsLocalization.map_units R s).ne_zero he
    have annih : a • x = 0 := by
      rw [←IsScalarTower.algebraMap_smul R,←he,mul_comm,mul_smul]
      change _ • (r • x) = 0
      rw [hr,smul_zero]
    refine ⟨a.natAbs,Int.natAbs_ne_zero.mpr ha,?_⟩
    rcases Int.natAbs_eq a with ha|ha
    · exact (natCast_zsmul x a.natAbs).symm.trans (ha ▸ annih)
    · rw [ha,neg_smul,natCast_zsmul,neg_eq_zero] at annih
      exact annih
  · rintro ⟨n,hn,he⟩
    have nn : algebraMap ℤ R (n:ℤ) ≠ 0 :=
      fun h => Nat.cast_ne_zero.mpr hn ((IsLocalization.to_map_eq_zero_iff R reg).mp h)
    refine ⟨⟨_,mem_nonZeroDivisors_of_ne_zero nn⟩,?_⟩
    change algebraMap ℤ R (n:ℤ) • x = 0
    rw [IsScalarTower.algebraMap_smul,natCast_zsmul,he]

abbrev integerAway (p : ℕ) := Localization (Submonoid.powers (p:ℤ))

def bettiQ (p : ℕ) (H : Subgroup (G p)) := finrank ℚ (HtwoR ℚ p H)

def torsionLocalized (p : ℕ) (H : Subgroup (G p)) :=
  Nat.card (Submodule.torsion (integerAway p) (HtwoR (integerAway p) p H))

theorem invariants_proof (ho : Open H) :
    bettiQ p H = b p H ∧ torsionLocalized p H = T p H := by
  refine ⟨rational_change ho,?_⟩
  have reg : Submonoid.powers (p:ℤ) ≤ (ℤ)⁰ := by
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have intloc : ∀ a : Algebra ℤ (integerAway p),
      @IsLocalization ℤ _ (Submonoid.powers (p:ℤ)) (integerAway p) _ a := by
    intro a
    convert Localization.isLocalization (M:=Submonoid.powers (p:ℤ)) using 1
    exact Subsingleton.elim _ _
  rw [←torsion_change ho]
  apply Nat.card_congr
  have he (x : HtwoR (integerAway p) p H) :
      x ∈ Submodule.torsion (integerAway p) (HtwoR (integerAway p) p H) ↔
        ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
    let mod : Module (integerAway p) (HtwoR (integerAway p) p H) := inferInstance
    exact @integral_annihilator (integerAway p) _ _ (intloc _) reg _ _ mod x
  exact Equiv.subtypeEquivRight he

end NonNormalTower
