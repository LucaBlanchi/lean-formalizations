module

public import Proofs.Representation
public import Proofs.Intersection

/-! Intersect a representation and its H-invariants with successive
kernels of central elements. The rank lost on each side is divisible by
the full cyclotomic degree. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {p d t : ℕ} {U V : Type} [Group U] [AddCommGroup V] [Module ℚ V]
  {D : ℕ → Subgroup U} {H : Subgroup U}

lemma mem_fix (ρ : U →* Module.End ℚ V) (x : U) (v : V) :
    v ∈ LinearMap.ker (ρ x - 1) ↔ ρ x v = v := by
  rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]; rfl

lemma rational_aux [FiniteDimensional ℚ V] [Fact p.Prime] (f : Filtration p D)
    (deep : H ≤ D d) (ρ : U →* Module.End ℚ V)
    (t : ℕ) (W : Submodule ℚ V) (inv : ∀ u, ∀ z ∈ W, ρ u z ∈ W)
    (triv : W ≤ linFixed ρ (D t)) :
    finrank ℚ (W ⊓ linFixed ρ H : Submodule ℚ V) ≡ finrank ℚ W
      [MOD Nat.totient (p^(d+1))] := by
  induction t generalizing W with
  | zero =>
    have sub : W ≤ linFixed ρ H := fun z hz h _ => triv hz h (by rw [f.start]; trivial)
    rw [inf_eq_left.mpr sub]
  | succ t ih =>
    induction W using WellFounded.induction (measure (fun T : Submodule ℚ V => finrank ℚ T)).wf with
    | h W rec =>
      by_cases sub : W ≤ linFixed ρ (D t)
      · exact ih W inv sub
      by_cases le : t < d
      · have good : W ≤ linFixed ρ H := fun z hz h hh => triv hz h (f.shrink le (deep hh))
        rw [inf_eq_left.mpr good]
      obtain ⟨z,hz,bad⟩ := Set.not_subset.mp sub
      change ¬∀ g ∈ D t, ρ g z = z at bad
      push Not at bad
      obtain ⟨g,hg,ne⟩ := bad
      let F := LinearMap.ker (ρ g-1)
      have stable : ∀ u, ∀ y ∈ W ⊓ F, ρ u y ∈ W ⊓ F := by
        intro u y hy
        refine ⟨inv _ _ hy.1,(mem_fix ..).mpr ?_⟩
        have cs : ρ g (ρ u y) = ρ u (ρ g y) :=
          f.swap (forget ρ) hg (show u ∈ D 0 by rw [f.start]; trivial) (by omega) (triv hy.1)
        rw [cs,(mem_fix ..).mp hy.2]
      have lt : finrank ℚ ↥(W ⊓ F) < finrank ℚ W := by
        by_contra! h
        have eq := Submodule.eq_of_le_of_finrank_le inf_le_left h
        have hz' : z ∈ W ⊓ F := eq.symm ▸ hz
        exact ne ((mem_fix ..).mp hz'.2)
      have small := rec (W ⊓ F) lt stable (le_trans inf_le_left triv)
      obtain ⟨x,hx,pow⟩ := f.roots (t-d) d g (by rwa [Nat.sub_add_cancel (by omega)])
      have ord : ∀ y ∈ W, (ρ x^(p^(d+1))) y = y := by
        intro y hy
        rw [←map_pow,pow_succ,pow_mul,pow]
        exact triv hy _ (f.step t g hg)
      have inv' : ∀ y ∈ W ⊓ linFixed ρ H, ρ x y ∈ W ⊓ linFixed ρ H := by
        intro y hy
        refine ⟨inv _ _ hy.1,fun a ha => ?_⟩
        have cs : ρ x (ρ a y) = ρ a (ρ x y) :=
          f.swap (forget ρ) hx (deep ha) (by omega) (triv hy.1)
        rw [←cs, hy.2 a ha]
      have e := rank_intersection W (ρ x) (inv x) ord
      have e' := rank_intersection (W ⊓ linFixed ρ H) (ρ x) inv' (fun y hy => ord y hy.1)
      rw [←map_pow,pow] at e e'
      rw [inf_right_comm] at small
      exact e'.symm.trans (small.trans e)

theorem rational_proof [FiniteDimensional ℚ V] [Fact p.Prime] (f : Filtration p D)
    (deep : H ≤ D d) (ρ : U →* Module.End ℚ V) (through : ∃ t, ∀ h ∈ D t, ρ h = 1) :
    finrank ℚ (linFixed ρ H) ≡ finrank ℚ V [MOD Nat.totient (p^(d+1))] := by
  obtain ⟨t,level⟩ := through
  have tr : ⊤ ≤ linFixed ρ (D t) := by
    intro z _ g hg
    rw [level g hg]; rfl
  have h := rational_aux f deep ρ t ⊤ (fun _ _ _ => trivial) tr
  rw [show (⊤ ⊓ linFixed ρ H : Submodule ℚ V) = linFixed ρ H from inf_eq_right.mpr le_top,
    finrank_top] at h
  exact h

end NonNormalTower
