module

public import Proofs.Admissible

/-! A sequence of witnesses to failure can be made triangular. Earlier
orbits pass the test at each selected time. Later ones have no fixed
points there. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Filter Topology

variable {E : Type} [Group E] [TopologicalSpace E] {p : ℕ} [Fact p.Prime] {H : ℕ → Subgroup E}

lemma OrbitApprox.single (a : OrbitApprox p H) (m : ℕ)
    (L : Subgroup E) (lo : Open L) :
    ∀ᶠ i in atTop, points (H i) L ≡ L.index [MOD p^m] := by
  obtain ⟨x,hx,ht⟩ := a Unit (fun _ => L) ⟨fun _ => lo,fun _ _ => Set.toFinite _⟩
  have he : x = (L.index : ℤ_[p]) := by rw [←hx.tsum_eq]; simp
  rw [he] at ht
  have ht₁ : Tendsto (fun i => (points (H i) L : ℤ_[p])) atTop (𝓝 (L.index : ℤ_[p])) := by simpa using ht
  filter_upwards [residue_limit m ht₁] with i hi
  rwa [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at hi

variable [IsTopologicalGroup E] [CompactSpace E]

lemma escaping (fg : DenseFG E) (a : OrbitApprox p H) (m : ℕ)
    (fails : ¬∀ᶠ n in atTop, ∀ L, Open L → points (H n) L ≡ L.index [MOD p^m]) :
    ∃ (i : ℕ → ℕ) (L : ℕ → Subgroup E), StrictMono i ∧ StrictMono (fun j => (L j).index) ∧
      (∀ j, Open (L j)) ∧ (∀ j, ¬ points (H (i j)) (L j) ≡ (L j).index [MOD p^m]) ∧
      ∀ j k, j < k → (H (i j)).index < (L k).index ∧
        points (H (i k)) (L j) ≡ (L j).index [MOD p^m] := by
  let T := ℕ × Subgroup E
  let P (x : T) := Open x.2 ∧ ¬ points (H x.1) x.2 ≡ x.2.index [MOD p^m]
  let r (x y : T) := x.1 < y.1 ∧ x.2.index < y.2.index ∧ (H x.1).index < y.2.index ∧
    points (H y.1) x.2 ≡ x.2.index [MOD p^m]
  suffices ∃ f : ℕ → T, (∀ n, P (f n)) ∧ ∀ j k, j < k → r (f j) (f k) by
    obtain ⟨f,good,pairs⟩ := this
    exact ⟨fun j => (f j).1,fun j => (f j).2,fun _ _ h => (pairs _ _ h).1,
      fun _ _ h => (pairs _ _ h).2.1,fun j => (good j).1,fun j => (good j).2,
      fun j k h => (pairs j k h).2.2⟩
  apply exists_seq_of_forall_finset_exists P r
  intro s good
  let b := s.sup fun x => max x.2.index (H x.1).index
  have small : ∀ᶠ i in atTop, ∀ L ∈ {L : Subgroup E | Open L ∧ L.index ≤ b},
      points (H i) L ≡ L.index [MOD p^m] :=
    (finite_bounded fg b).eventually_all.mpr fun L h => a.single m L h.1
  have bad : ∃ n, (s.sup Prod.fst < n ∧ ∀ L ∈ {L : Subgroup E | Open L ∧ L.index ≤ b},
      points (H n) L ≡ L.index [MOD p^m]) ∧
      ¬∀ L, Open L → points (H n) L ≡ L.index [MOD p^m] := by
    by_contra! h
    apply fails
    filter_upwards [eventually_gt_atTop (s.sup Prod.fst),small] with n hn hs
    exact h n ⟨hn,hs⟩
  obtain ⟨n,⟨hn,hs⟩,bad'⟩ := bad
  push Not at bad'
  obtain ⟨L,lo,he⟩ := bad'
  have large : b < L.index := lt_of_not_ge fun h => he (hs L ⟨lo,h⟩)
  refine ⟨(n,L),⟨lo,he⟩,fun x hx => ?_⟩
  have e : max x.2.index (H x.1).index ≤ b := Finset.le_sup
    (f:=fun y => max y.2.index (H y.1).index) hx
  obtain ⟨e₁,e₂⟩ := max_le_iff.mp e
  exact ⟨(Finset.le_sup (f:=Prod.fst) hx).trans_lt hn,e₁.trans_lt large,e₂.trans_lt large,
    hs _ ⟨(good x hx).1,e₁⟩⟩

end NonNormalTower
