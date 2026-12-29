module
public import Proofs.Ring
public import Mathlib.GroupTheory.FiniteAbelian.Basic
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]


theorem projection : ∃ φ : W p K →+ R p, red p (φ 1) ≠ 0 := by
  classical
  obtain ⟨ι, _, n, _, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (W p K)
  let E := e.trans (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (n i))).toAddEquiv
  have hn : E (p • 1) ≠ 0 := by
    rw [← map_zero E, E.injective.ne_iff, ← inc_red, map_one, ← map_zero (inc p (K := K))]
    exact inc_inj.ne one_ne_zero
  obtain ⟨i,hi⟩ : ∃ i, E (p • 1) i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let π : W p K →+ ZMod (n i) := ⟨⟨fun x => E x i, by simp⟩, by intros; simp⟩
  have hdiv : n i ∣ p ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have H := congrFun (congrArg E (pp (p := p) (E.symm 1))) i
    rw [map_nsmul,map_nsmul,E.apply_symm_apply,map_zero] at H
    simpa [← mul_smul, pow_two, nsmul_eq_mul] using H
  have hni : n i = p ^ 2 := by
    obtain ⟨m,hm,h⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdiv
    by_cases h2 : m = 2
    · exact h2 ▸ h
    exfalso
    apply hi
    rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul]
    have hm' : (p : ZMod (n i)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (by rw [h]; simpa using (pow_dvd_pow p (show m ≤ 1 by omega)))
    rw [hm',zero_mul]
  let e' : ZMod (n i) ≃+* R p := by rw [hni]; exact TruncatedWittVector.zmodEquivTrunc p 2
  refine ⟨e'.toAddEquiv.toAddMonoidHom.comp π,fun h => hi ?_⟩
  change π (p • 1) = 0
  apply e'.injective
  change red p (e' (π 1)) = 0 at h
  rw [map_nsmul,map_nsmul,← inc_red,h,map_zero,map_zero]

