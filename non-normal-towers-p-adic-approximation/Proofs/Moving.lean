module

public import Proofs.Cyclic

/-! Partition into fixed and moving parts at the last nontrivial level. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Set

variable {p d t : ℕ} {U X : Type} [Group U] {D : ℕ → Subgroup U} {H : Subgroup U}

lemma Filtration.swap (f : Filtration p D) (ρ : Motion U X)
    {i j : ℕ} {g h : U} (hg : g ∈ D i) (hh : h ∈ D j)
    (lt : t ≤ i+j+1) {z : X} (fix : z ∈ fixed ρ (D t)) :
    ρ g (ρ h z) = ρ h (ρ g z) := by
  have E := fix _ (f.shrink lt (f.comm i j g h hg hh))
  simpa using congrArg (ρ (h*g)) E

lemma Filtration.moved [Finite X] [Fact p.Prime] (f : Filtration p D)
    (deep : H ≤ D d) (ρ : Motion U X) (t : ℕ) (S : Set X)
    (inv : ∀ u, MapsTo (ρ u) S S) (triv : S ⊆ fixed ρ (D t)) :
    p^(d+1) ∣ (S \ fixed ρ H).ncard := by
  induction t generalizing S with
  | zero =>
    have sub : S ⊆ fixed ρ H := fun z hz h _ => triv hz h (by rw [f.start]; trivial)
    simp [sdiff_eq_empty.mpr sub]
  | succ t ih =>
    induction S using WellFounded.induction (measure (fun T : Set X => T.ncard)).wf with
    | h S rec =>
      by_cases sub : S ⊆ fixed ρ (D t)
      · exact ih S inv sub
      by_cases le : t < d
      · have good : S ⊆ fixed ρ H := fun z hz h hh => triv hz h (f.shrink le (deep hh))
        simp [sdiff_eq_empty.mpr good]
      obtain ⟨z,hz,bad⟩ := Set.not_subset.mp sub
      change ¬∀ g ∈ D t, ρ g z = z at bad
      push Not at bad
      obtain ⟨g,hg,ne⟩ := bad
      let F : Set X := {y ∈ S | ρ g y = y}
      have fs : F ⊆ S := fun _ h => h.1
      have stable : ∀ u, MapsTo (ρ u) F F := by
        intro u y hy
        refine ⟨inv _ hy.1,?_⟩
        rw [f.swap ρ hg (show u ∈ D 0 by rw [f.start]; trivial) (by omega) (triv hy.1),hy.2]
      have lt : F.ncard < S.ncard :=
        Set.ncard_lt_ncard ⟨fs,fun k => ne (k hz).2⟩
      have small := rec F lt stable (fs.trans triv)
      obtain ⟨x,hx,pow⟩ := f.roots (t-d) d g (by rwa [Nat.sub_add_cancel (by omega)])
      let A := S \ fixed ρ H
      let B := F \ fixed ρ H
      have sub' : B ⊆ A := fun _ h => ⟨fs h.1,h.2⟩
      rw [←Set.ncard_sdiff_add_ncard_of_subset sub']
      refine dvd_add (cyclic_dvd (ρ x) (A \ B) ?_ ?_ ?_) small
      · rintro y ⟨⟨hs,hn⟩,nb⟩
        have hn' : ρ x y ∉ fixed ρ H := by
          intro h
          apply hn
          intro a ha
          apply (ρ x).injective
          rw [f.swap ρ hx (deep ha) (by omega) (triv hs), h a ha]
        refine ⟨⟨inv _ hs,hn'⟩,fun h => nb ⟨⟨hs,?_⟩,hn⟩⟩
        apply (ρ x).injective
        rw [←f.swap ρ hg (show x ∈ D 0 by rw [f.start]; trivial) (by omega) (triv hs)]
        exact h.1.2
      · intro y hy
        rw [←map_pow,pow_succ,pow_mul,pow]
        exact triv hy.1.1 _ (f.step t g hg)
      · intro y hy
        rw [←map_pow,pow]
        exact fun e => hy.2 ⟨⟨hy.1.1,e⟩,hy.1.2⟩

theorem fixed_proof [Finite X] [Fact p.Prime] (f : Filtration p D)
    (deep : H ≤ D d) (ρ : Motion U X) (through : ∃ t, D t ≤ ρ.ker) :
    (fixed ρ H).ncard ≡ Nat.card X [MOD p^(d+1)] := by
  obtain ⟨t,level⟩ := through
  have tr : (univ : Set X) ⊆ fixed ρ (D t) := by
    intro z _ g hg
    rw [show ρ g = 1 from level hg]; rfl
  have h := f.moved deep ρ t univ (fun _ _ _ => trivial) tr
  rw [←Set.ncard_univ, ←Set.ncard_sdiff_add_ncard_of_subset (subset_univ (fixed ρ H))]
  exact (Nat.modEq_zero_iff_dvd.mpr h |>.add_right _ |>.trans (by rw [zero_add])).symm

end NonNormalTower
