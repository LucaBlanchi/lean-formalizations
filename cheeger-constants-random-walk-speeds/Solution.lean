module
public import Proofs

@[expose] public section
noncomputable section
namespace Cheeger
open Finset Classical Filter
variable {G : Type} [Group G]

theorem degree_four (c : ℝ) (lo : 1/4 ≤ c) (hi : c ≤ 1/2) :
    ∃ (H : Type) (_ : Group H) (t a : H), Marked t a ∧ EdgeCheeger t a c := by
  exact realize c lo hi

theorem quantitative {d : ℕ} (hd : 6 ≤ d) {c : ℝ} (lo : 1 ≤ d*c) (hi : d*c ≤ d-4) :
    Spectrum d c := by
  exact interval hd lo hi

theorem compact_intervals {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ c ∈ Set.Icc a b, Spectrum d c := by
  exact compact_range ha hb

theorem spectrum_iff (c : ℝ) : (∃ d : ℕ, 2 ≤ d ∧ Spectrum d c) ↔ 0 ≤ c ∧ c < 1 := by
  exact full_range c

theorem quotient_cheeger :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (s b : G) (q : G →* H),
      Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧
      Marked s b ∧ Marked (q s) (q b) ∧ Function.Surjective q ∧
      Nonempty (q.ker ≃* FreeGroup (Fin 4)) ∧ EdgeCheeger s b (1/3) ∧
      EdgeCheeger (q s) (q b) (1/3) := by
  exact Four.example_four

namespace Speed

/-- The expected distance divided by time converges, also for periodic walks. -/
theorem limit_exists (A : Finset G) (h : A.Nonempty) :
    ∃ v ∈ Set.Icc (0:ℝ) 1, HasSpeed A v := by
  exact speed_exists h

/-- Both coordinates refer to one marking of degree d. -/
theorem joint_iff (c v : ℝ) :
    (∃ d : ℕ, 2 ≤ d ∧ PairAt d c v) ↔
      (c = 0 ∧ v = 0) ∨ (0 ≤ c ∧ c < 1 ∧ 0 < v ∧ v < 1) := by
  exact pair_range c v

/-- The degree threshold is uniform on the whole compact set. -/
theorem joint_compact {K : Set (ℝ × ℝ)} (k : IsCompact K)
    (sub : K ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ z ∈ K, PairAt d z.1 z.2 := by
  exact pair_compact k sub

/-- Zero expansion and derived length at most five. -/
theorem vertical_iff (v : ℝ) :
    (∃ d : ℕ, 2 ≤ d ∧ SolvableAt d v) ↔ 0 ≤ v ∧ v < 1 := by
  exact solvable_range v

theorem vertical_compact {a b : ℝ} (p : 0 < a) (q : b < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ v ∈ Set.Icc a b, SolvableAt d v := by
  exact solvable_compact p q

/-- A nondegenerate interval at one fixed degree, without a solvability condition. -/
theorem degree_237 : ∃ a b : ℝ, a < b ∧ ∀ v ∈ Set.Icc a b,
    ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = 237 ∧ HasSpeed S v := by
  exact Mini.speeds

theorem quotient_speed :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (A : Finset G) (q : G →* H),
      Group.IsFinitelyPresented G ∧ Group.IsFinitelyPresented H ∧
      GoodMark A ∧ A.card = 20 ∧ GoodMark (A.image q) ∧ (A.image q).card = 20 ∧
      Function.Surjective q ∧ Set.InjOn q A ∧ Nonempty (q.ker ≃* FreeGroup (Fin 6)) ∧
      HasSpeed A (1/2) ∧ HasSpeed (A.image q) (1/2) := by
  exact counterexample

end Speed
end Cheeger
