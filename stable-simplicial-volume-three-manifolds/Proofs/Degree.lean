module

public import Proofs.Normal
public import Proofs.Towers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace JSJLocal

open Monoid Filter Topology

variable {A : Type} [Group A] {H : ℕ → Subgroup (Free A)}

theorem escaping {g : Free A} (h : Antitone H) (hi : (⨅ i, H i) = ⊥)
    (hg : g ≠ 1) : ∀ᶠ i in atTop, g ∉ H i := by
  have ha : ¬ ∀ i, g ∈ H i := fun ha => hg (by
    have := Subgroup.mem_iInf.mpr ha
    rwa [hi, Subgroup.mem_bot] at this)
  obtain ⟨i, hh⟩ := not_forall.mp ha
  exact eventually_atTop.mpr ⟨i, fun j hij hgj => hh (h hij hgj)⟩

theorem degree_growth (h : Antitone H) (hi : (⨅ i, H i) = ⊥)
    (hf : ∀ i, (H i).FiniteIndex) :
    Tendsto (fun i => (H i).index) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  let f := fun j : Fin n => shift A (j.val : ℤ)
  have he : ∀ᶠ i in atTop, ∀ j k : Fin n, (↑(f j) : Free A ⧸ H i) = ↑(f k) → j = k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ _ => hjk
    have hg : (f j)⁻¹ * f k ≠ 1 := by
      intro hx
      have hh := Coprod.inr_injective (inv_mul_eq_one.mp hx)
      have := congrArg Multiplicative.toAdd hh
      exact hjk (Fin.ext (Int.ofNat_injective this))
    exact (escaping h hi hg).mono fun _ he' e => (he' (QuotientGroup.eq.mp e)).elim
  filter_upwards [he] with i hinj
  have := Nat.card_le_card_of_injective (fun j => (↑(f j) : Free A ⧸ H i)) (fun _ _ => hinj _ _)
  rw [Nat.card_fin] at this
  exact this

theorem eventually_free [Nontrivial A] (h : Antitone H) (hi : (⨅ i, H i) = ⊥)
    (hn : ∀ i, (H i).Normal) :
    ∀ᶠ i in atTop, fixedCosets (H i) = ∅ := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  let g : Free A := Coprod.inl a
  have hg : g ≠ 1 := fun e => ha (Coprod.inl_injective (e.trans (map_one _).symm))
  filter_upwards [escaping h hi hg] with i he
  apply Set.eq_empty_of_forall_notMem
  intro z hz
  induction z using QuotientGroup.induction_on with | _ y =>
    have hh := QuotientGroup.eq.mp (show (↑y : Free A ⧸ H i) = ↑(g * y) from (hz a).symm)
    apply he
    simpa [← mul_assoc] using (hn i).conj_mem _ hh y

end JSJLocal
