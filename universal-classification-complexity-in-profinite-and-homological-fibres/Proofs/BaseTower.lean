module

public import Proofs.Farber
public import Proofs.RetractProperties

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter Monoid FreeBase SemidirectProduct ProfiniteFibres.Dilation

variable {Y K : Type} [Group K]
variable (δ : Torus →* MulAut K)

def Neutral (Y : Type) (δ : Torus →* MulAut K) (k : ℕ → ℕ) (V : ℕ → Subgroup (P Y δ)) :=
  ∀ n, ∀ᶠ i in atTop, ∀ (v : FreeGroup Y) (x : P Y δ),
    full_twist _ δ (shiftWord Y (k i) v) x ∈ V n ↔ x ∈ V n

lemma base_tower (Y : Type) [Finite Y] [Nonempty Y]
    [Group.IsFinitelyPresented K] [Group.ResiduallyFinite K] :
    ∃ (k : ℕ → ℕ) (V : ℕ → Subgroup (P Y δ)), Farber V ∧ Neutral Y δ k V := by
  have : Group.ResiduallyFinite (P Y δ) := total_rf δ
  have : Group.IsFinitelyPresented (P Y δ) := total_fp δ
  have : Countable (P Y δ) := countable
  obtain ⟨k,N,he,hs⟩ := witnesses (substP Y δ) (separates_P δ)
  let W (i : ℕ) := (N i).toSubgroup.comap (substP Y δ (k i))
  refine ⟨k,cuts W,cuts_farber _ (fun g hg => ?_),?_⟩
  · obtain ⟨i,hi⟩ := hs g hg
    exact ⟨i,fun h => hi ((QuotientGroup.eq_one_iff _).mpr h)⟩
  intro n
  induction n with
  | zero => exact Eventually.of_forall (by simp [cuts])
  | succ n ih =>
    filter_upwards [ih,he n] with i hi hh v x
    rw [cuts,Subgroup.mem_inf,Subgroup.mem_inf,hi]
    have e := untwisted δ ((test (N n)).comp (substP Y δ (k n)))
      (invisible_word δ (test (N n)) (hh _) v) x
    simp only [W,Subgroup.mem_comap]
    apply and_congr_right'
    rw [← QuotientGroup.eq_one_iff,← QuotientGroup.eq_one_iff]
    exact iff_of_eq (congrArg (· = 1) e)

end ProfiniteFibres.Tower
