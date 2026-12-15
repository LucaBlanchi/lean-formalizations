module

public import Matrices.LocalOrderLower
public import Matrices.LocalOrderUpper
public import Matrices.LocalOrderSaturation

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module Finset

/-- Uniform weighted count in a complete finite residue space. The common
modulus may be any multiple of all the lattice indices and of the screen modulus. -/
theorem PowerOrder.screen_count {a k p d C E : ℕ} {O : Type} [CommRing O]
    [IsAddTorsionFree O] (P : PowerOrder O k) [Fact p.Prime] (hd : a*(k+1) = d)
    (c : Basis (Fin d) ℤ (Fin a → O))
    (hC : p^(E-1) ≤ C)
    (h : ∀ F : MvPolynomial (Fin (a*d)) ℤ,F.totalDegree ≤ d →
      MvPolynomial.map (Int.castRingHom (ZMod p)) F ≠ 0 →
      (p^E)^(a*d) ≤ C * (goodResidues (p^E) F).card)
    (s : Finset (Submodule ℤ (Fin a → O))) (hs : ∀ H ∈ s,P.IsLocal p H) :
    s.card ≤ C * fiberCost p d a (P.R.toAddSubgroup.index.factorization p) C := by
  classical
  have hp := (Fact.out : p.Prime)
  let : Module.Free ℤ (Fin a → O) := Module.Free.of_basis c
  let : Module.Finite ℤ (Fin a → O) := Module.Finite.of_basis c
  let q := p^E * ∏ H ∈ s,H.toAddSubgroup.index
  have hq (H) (hH : H ∈ s) : H.toAddSubgroup.index ∣ q :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem _ hH) _
  have hr : p^E ∣ q := dvd_mul_right _ _
  have h₀ (H) (hH : H ∈ s) : H.toAddSubgroup.index ≠ 0 := by
    obtain ⟨i,hi⟩ := (hs H hH).1
    rw [hi]
    exact pow_ne_zero i hp.ne_zero
  have hq0 : q ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (prod_ne_zero_iff.mpr h₀)
  let Ω := Samples (Fin a → O) a q
  let : Finite Ω := samples_finite _ _ hq0
  let : Fintype Ω := Fintype.ofFinite Ω
  apply weighted_double_count (Ω := Ω) s (fun H => H.toAddSubgroup.index^a)
    (sampleGood (p^E)) (samplesIn (a := a) (q := q)) (fun H hH => samplesIn_weight H (hq H hH))
  · intro H hH
    let : H.toAddSubgroup.FiniteIndex := ⟨h₀ H hH⟩
    have hh : finrank ℤ H = d := H.toAddSubgroup.finrank_eq_of_finiteIndex.trans (by
      rw [finrank_eq_card_basis c,Fintype.card_fin])
    let b := Module.finBasisOfFinrankEq ℤ H hh
    let e := (Fintype.equivFinOfCardEq (α := Fin a × Fin d) (by simp : _ = a*d)).symm
    apply sample_lower b e c hr (hq H hH)
    apply h
    · exact (determinantForm_degree _).trans_eq (Fintype.card_fin d)
    · exact columnEntry_primitive _ (saturated_basis b (hs H hH).2.2) e c hp
  · intro x hx
    rw [← sum_filter]
    apply P.fiber_upper hp hd c rfl hC (Quotient.out x) hx
    · intro H hH
      exact (mem_samplesIn H x).mp (mem_filter.mp hH).2
    · intro H hH
      exact (hs H (mem_filter.mp hH).1).2.1
    · intro H hH
      exact (hs H (mem_filter.mp hH).1).1

end
end Matrices.LocalOrder
