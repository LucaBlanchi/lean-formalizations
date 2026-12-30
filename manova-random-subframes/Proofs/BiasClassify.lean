module

public import Proofs.BiasReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}
open scoped Fin.CommRing
variable {r : ℕ} [NeZero r] {V : Type} [DecidableEq V] {f : Cycle r → V}
variable {i d k : Cycle r} {b : Bool}

theorem reflection {d : Cycle r} (h : good f) (ht : turns f d)
    (hb : b = true ↔ f d=f (d+half r)) : Setoid.ker f = relation d b := by
  have he (i : Cycle r) : f i=f (d+d-i) := by
    simpa only [add_sub_cancel,sub_sub_eq_add_sub,←add_sub_assoc] using
      h.mirror (x:=d) (y:=d) rfl ht (i-d)
  have h1 (i : Cycle r) (hi : project i=project d) : b=true ↔ f i=f (i+half r) := by
    rcases (project_eq i d).mp hi with rfl|rfl
    · exact hb
    rw [add_assoc,half_pair,add_zero,eq_comm (a:=f (d+half r))]
    exact hb
  have h2 (i k : Cycle r) (hi : project i ≠ project d) (hk : f i=f k) :
      k=i ∨ k=partner d b i := by
    have hu : i ≠ partner d b i := fun h => hi (partner_self.mp h).2
    exact h.2.1.two hu (by rw [partner_off hi];exact he _) hk.symm
  apply Setoid.ext
  intro i k
  change f i=f k ↔ k=i ∨ k=partner d b i
  constructor
  · intro hk
    by_cases hi : project i=project d
    · by_cases hg : project k=project d
      · rcases (project_eq k i).mp (hg.trans hi.symm) with hki|hki
        · exact Or.inl hki
        right
        rw [partner_axis hi,ite_eq_left ((h1 i hi).mpr (by rwa [←hki]))]
        exact hki
      rcases h2 k i hg hk.symm with hh|hh
      · exact Or.inl hh.symm
      exact Or.inr (by rw [hh,partner_twice d b k])
    exact h2 i k hi hk
  rintro (rfl|rfl)
  · rfl
  by_cases hi : project i=project d
  · rw [partner_axis hi]
    split
    next hx => exact (h1 i hi).mp hx
    rfl
  rw [partner_off hi]
  exact he _

theorem recenter (h : project i=project d) : relation i b = relation d b := by
  apply Setoid.ext
  intro x y
  change (y=x ∨ y=partner i b x) ↔ (y=x ∨ y=partner d b x)
  rw [partner,partner,(axis i d).mpr h,h]

theorem two_pairs (d : Cycle 2) : relation d true = periodic 2 := by
  have hu : ∀ i j k : Cycle 2, (k=j ∨ k=partner i true j) ↔ project j = project k := by decide
  exact Setoid.ext (hu d)

theorem classify (h : good f) :
    Setoid.ker f=periodic r ∨ (∃ i : Fin r, Setoid.ker f=relation (firstHalf i) false) ∨
      (2<r ∧ ∃ i : Fin r, Setoid.ker f=relation (firstHalf i) true) := by
  by_cases hx : ∀ i, ¬turns f i
  · exact Or.inl (no_turn h hx)
  push Not at hx
  obtain ⟨d,hd⟩ := hx
  have hc : project d=project (firstHalf (project d)) := (project_first _).symm
  by_cases hb : f d=f (d+half r)
  · have hh := reflection h hd (b:=true) (by simp [hb])
    have hr := r_pos r
    by_cases hl : r=1
    · subst r
      exact (h.1 d (by exact hb)).elim
    by_cases hs : r=2
    · subst r; exact Or.inl (hh.trans (two_pairs d))
    exact Or.inr (Or.inr ⟨by omega,project d,hh.trans (recenter hc)⟩)
  have hh := reflection h hd (b:=false) (by simp [hb])
  exact Or.inr (Or.inl ⟨project d,hh.trans (recenter hc)⟩)


end Bias

end ManovaMoments
