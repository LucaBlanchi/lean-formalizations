module

public import Proofs.FinitelyAveraged
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical

open Filter Finset
open scoped Topology
variable {A : Type}

variable [CommGroup A]

theorem invariant_mean (A : Type) [CommGroup A] : Nonempty (Mean A) := by
  let I := Finset A × ℕ
  let u := Ultrafilter.of (atTop : Filter I)
  let t (i : I) := Classical.choice (approx_exists (Nat.succ_pos i.2) i.1)
  let F (f : A → ℝ) (i : I) := (t i).eval f
  let B (f : A → ℝ) := ∃ C : ℝ, ∀ a, |f a| ≤ C
  have hh (f : A → ℝ) : ∃ c : ℝ, B f → Tendsto (F f) (u : Filter I) (𝓝 c) := by
    by_cases h : B f
    · obtain ⟨C,hC⟩ := h
      have hm : Set.Icc (-C) C ∈ u.map (F f) :=
        show ∀ᶠ i in (u : Filter I), F f i ∈ Set.Icc (-C) C from
          Eventually.of_forall fun i => abs_le.mp ((t i).bound _ _ hC)
      obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
      exact ⟨c,fun _ => by rwa [Tendsto,← Ultrafilter.coe_map]⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose L hL using hh
  refine ⟨⟨L,?_,?_,?_,?_⟩⟩
  · intro c
    apply tendsto_nhds_unique_of_eventuallyEq
      (hL (fun _ => c) ⟨|c|,fun _ => le_rfl⟩) tendsto_const_nhds
    exact Eventually.of_forall fun i => (t i).const _
  · intro f C h
    exact le_of_tendsto (hL _ ⟨C,h⟩).abs (Eventually.of_forall fun i => (t i).bound _ _ h)
  · intro f g C D h k
    have hb : B (fun x => f x - g x) :=
      ⟨C+D,fun x => (abs_sub _ _).trans (add_le_add (h x) (k x))⟩
    apply tendsto_nhds_unique_of_eventuallyEq (hL _ hb) ((hL _ ⟨C,h⟩).sub (hL _ ⟨D,k⟩))
    exact Eventually.of_forall fun i => (t i).sub _ _
  intro a f C h
  let g (x) := f (a*x)
  have he := ((hL g ⟨C,fun x => h _⟩).sub (hL _ ⟨C,h⟩)).abs
  by_contra hn
  let d := |L g - L f|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hN⟩ := exists_nat_gt ((2*C)/(d/2))
  have hs : ∀ᶠ i in (u : Filter I), ({a},n) ≤ i :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  have hl : d ≤ d/2 := by
    apply le_of_tendsto he
    filter_upwards [hs] with i hi
    have ha : a ∈ i.1 := hi.1 (mem_singleton_self _)
    apply ((t i).left a ha f C h).trans
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hN
    rw [mul_comm (d/2)]
    exact hN.le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show n ≤ i.2+1 from hi.2.trans (Nat.le_succ _))) (by positivity))
  linarith

end ProfiniteFibres.Bounded
