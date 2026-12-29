module

public import Proofs.Orbits
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Card

/-! Uniform filtration and the exact size of a free cyclic orbit. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Set Function

variable {p d t : ℕ} {U X : Type} [Group U]

/-- The properties of the lower p-series used in Section 2. -/
structure Filtration (p : ℕ) (D : ℕ → Subgroup U) : Prop where
  start : D 0 = ⊤
  shrink : Antitone D
  step : ∀ i g, g ∈ D i → g^p ∈ D (i+1)
  roots : ∀ i j g, g ∈ D (i+j) → ∃ x ∈ D i, x^(p^j) = g
  comm : ∀ i j g h, g ∈ D i → h ∈ D j → (h*g)⁻¹*(g*h) ∈ D (i+j+1)

def fixed (ρ : Motion U X) (H : Subgroup U) : Set X :=
  {z | ∀ h ∈ H, ρ h z = z}

lemma period_dvd [Finite X] (f : Equiv.Perm X) (S : Set X)
    (inv : MapsTo f S S) (n : ℕ) (pos : 0 < n) (period : ∀ z ∈ S, minimalPeriod f z = n) :
    n ∣ S.ncard := by
  induction S using WellFounded.induction (measure (fun T : Set X => T.ncard)).wf with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with h|⟨z,hz⟩
    · simp [h]
    have hn := period z hz
    let g : Fin n → X := fun j => f^[j.val] z
    let A := Set.range g
    have ginj : Injective g := by
      intro i j h
      have hh := iterate_injOn_Iio_minimalPeriod (f:=f) (x:=z)
      rw [hn] at hh
      exact Fin.ext (hh i.isLt j.isLt h)
    have ca : A.ncard = n := by rw [show A = _ from rfl,ncard_range_of_injective ginj,Nat.card_fin]
    have sub : A ⊆ S := by
      rintro _ ⟨i,rfl⟩
      exact inv.iterate i hz
    have diff : MapsTo f (S \ A) (S \ A) := by
      rintro y ⟨hy,ne⟩
      refine ⟨inv hy,?_⟩
      rintro ⟨i,hi⟩
      apply ne
      cases eq : i.val with
      | zero =>
        refine ⟨⟨n-1,by omega⟩,f.injective ?_⟩
        change f (f^[n-1] z) = f y
        change f^[i.val] z = f y at hi
        rw [eq,iterate_zero_apply] at hi
        rw [←iterate_succ_apply' (f:=⇑f),show (n-1).succ = n by omega]
        exact (show IsPeriodicPt f n z from hn ▸ isPeriodicPt_minimalPeriod f z).eq.trans hi
      | succ j =>
        refine ⟨⟨j,by omega⟩,f.injective ?_⟩
        change f^[i.val] z = f y at hi
        rw [eq,iterate_succ_apply'] at hi
        exact hi
    have e := ncard_sdiff_add_ncard_of_subset sub
    have small : (S \ A).ncard < S.ncard := by omega
    rw [←e,ca]
    exact dvd_add (ih _ small diff fun y hy => period y hy.1) (dvd_refl _)

lemma cyclic_dvd [Finite X] [Fact p.Prime] (f : Equiv.Perm X) (S : Set X)
    (inv : MapsTo f S S) (returns : ∀ z ∈ S, (f^(p^(d+1))) z = z)
    (free : ∀ z ∈ S, (f^(p^d)) z ≠ z) :
    p^(d+1) ∣ S.ncard := by
  refine period_dvd f S inv _ (pow_pos (Fact.out : Nat.Prime p).pos _) ?_
  intro z hz
  have h : IsPeriodicPt f (p^(d+1)) z := by
    change f^[p^(d+1)] z = z
    rw [←Equiv.Perm.coe_pow]
    exact returns z hz
  obtain ⟨j,le,eq⟩ := (Nat.dvd_prime_pow (Fact.out : Nat.Prime p)).mp h.minimalPeriod_dvd
  by_cases e : j = d+1
  · rw [eq,e]
  have ret := isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (show minimalPeriod f z ∣ p^d by rw [eq]; exact pow_dvd_pow _ (by omega))
  apply (free z hz).elim
  rw [Equiv.Perm.coe_pow]
  exact ret

end NonNormalTower
