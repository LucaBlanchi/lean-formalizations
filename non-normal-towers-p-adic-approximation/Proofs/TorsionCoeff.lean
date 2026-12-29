module

public import Proofs.Ambient
public import Proofs.TestFinal

/-! Prime-to-p torsion equals the full torsion for ℤ[1/p]-modules. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime]

def Inverted (p : ℕ) (R : Type) [CommRing R] := IsLocalization (Submonoid.powers (p:ℤ)) R

omit hp in
lemma away_local : Inverted p (integerAway p) := by
  unfold Inverted
  convert Localization.isLocalization (M:=Submonoid.powers (p:ℤ)) using 1
  exact Subsingleton.elim _ _

variable {E A B R : Type} [Group E] [AddCommGroup A] [AddCommGroup B] [CommRing R]
  (inv : Inverted p R)

include inv in
omit hp in
lemma unit_inv : IsUnit (p:R) := by
  have : IsLocalization (Submonoid.powers (p:ℤ)) R := inv
  have u := IsLocalization.map_units R (⟨(p:ℤ),1,pow_one _⟩ : Submonoid.powers (p:ℤ))
  change IsUnit (algebraMap ℤ R (p:ℤ)) at u
  simpa using u

include inv in
def fullTor [Module R B] : (Submodule.torsion R B) ≃ Away p B := by
  have loc : IsLocalization (Submonoid.powers (p:ℤ)) R := inv
  have reg : Submonoid.powers (p:ℤ) ≤ (ℤ)⁰ := by
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  apply Equiv.subtypeEquivRight
  intro x
  rw [integral_annihilator _ reg]
  constructor
  · rintro ⟨n,hn,kill⟩
    obtain ⟨k,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
    refine ⟨m,(hp.out.coprime_iff_not_dvd.mpr hm).symm,?_⟩
    apply ((unit_inv inv).pow k).smul_eq_zero.mp
    rw [←Nat.cast_pow,Nat.cast_smul_eq_nsmul,←mul_smul,kill]
  · rintro ⟨n,co,kill⟩
    exact ⟨n,fun h => hp.out.ne_one (by simpa [h] using co),kill⟩

variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  {U : Type} [Group U] {D : ℕ → Subgroup U} {N : ℕ → Subgroup E}
  [Module R A] [Module R B]

include inv in
theorem local_test_proof (v : VirtualBasis p N) (fg : DenseFG E) (C : Deck E R A B)
    (fin : ∀ i, Finite (Submodule.torsion R (C.downstairs (N i)))) :
    TestLimit p (fun H => Nat.card (Submodule.torsion R (C.downstairs H))) := by
  simpa only [fun H => Nat.card_congr (fullTor (B:=C.downstairs H) inv)] using
    tor_test_proof v fg C (fun i => by
      have := fin i
      exact Finite.of_equiv _ (fullTor inv)) (unit_inv inv)

include inv in
theorem local_ambient_proof (ι : U →* E) (inj : Function.Injective ι)
    (basis : Descending (fun i => (D i).map ι))
    (f : Filtration p D) (idx : ∀ i, (D i).FiniteIndex) (C : Deck E R A B)
    (fin : ∀ i, Finite (Submodule.torsion R (C.downstairs ((D i).map ι)))) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => Nat.card (Submodule.torsion R (C.downstairs H))) (fun d => p^(d+1)) := by
  simpa only [fun H => Nat.card_congr (fullTor (B:=C.downstairs H) inv)] using
    ambient_tor ι inj basis f idx C (fun i => by
      have := fin i
      exact Finite.of_equiv _ (fullTor inv)) (unit_inv inv)

end NonNormalTower
