module

public import Proofs.Cardinality
public import Proofs.SharpCovers

/-! Exact sharpness directly in cellular cohomology over the coefficient
rings occurring in Theorem 1. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Mapping Filter Topology
open scoped nonZeroDivisors

variable {p A : ℕ} [hp : Fact p.Prime] {Y : Type} [Finite Y]

lemma rank_change_single (α : Motion (Bg A) Y) :
    finrank ℚ (cellCoeff ℚ α) = finrank ℤ (CellH α) := by
  have := cell_local ℚ α (ℤ)⁰ le_rfl
  rw [IsLocalization.finrank_eq ℚ (ℤ)⁰ le_rfl]
  exact IsLocalizedModule.finrank_eq (ℤ)⁰ (scalarMap ℚ α) le_rfl

lemma torsion_change_single {R : Type} [CommRing R] (inv : Inverted p R)
    (α : Motion (Bg A) Y) :
    Nat.card (Submodule.torsion R (cellCoeff R α)) = Nat.card (Away p (CellH α)) := by
  have reg : Submonoid.powers (p:ℤ) ≤ (ℤ)⁰ := by
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have loc : IsLocalization (Submonoid.powers (p:ℤ)) R := inv
  have := cell_local R α _ reg
  rw [←retained (p:=p) (scalarMap R α)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => integral_annihilator _ reg x)

theorem exact_sharp_proof (p : ℕ) [Fact p.Prime] :
    let b := fun n => finrank ℚ (cellCoeff ℚ (torus p n))
    let T := fun n => Nat.card (Submodule.torsion (integerAway p)
      (cellCoeff (integerAway p) (shift (slope p) p n)))
    (Tendsto (fun n => (b n : ℤ_[p])) atTop (𝓝 0) ∧
      ∀ d, (p:ℤ_[p])^d ∣ (b d : ℤ_[p]) ∧ ¬(p:ℤ_[p])^(d+1) ∣ (b d : ℤ_[p])) ∧
    ∃ x : ℤ_[p], Tendsto (fun n => (T n : ℤ_[p])) atTop (𝓝 x) ∧
      ∀ d, (p:ℤ_[p])^(d+1) ∣ (T d : ℤ_[p])-x ∧ ¬(p:ℤ_[p])^(d+2) ∣ (T d : ℤ_[p])-x := by
  have fin (n : ℕ) : Finite (ZMod (p^n)) := inferInstance
  simp only [fun n => rank_change_single (torus p n),fun n =>
    torsion_change_single (p:=p) away_local (shift (slope p) p n)]
  exact ⟨rat_example p,tor_example p⟩

end NonNormalTower
