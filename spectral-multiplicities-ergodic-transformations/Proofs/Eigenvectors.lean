module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section

namespace SpectralMultiplicity
open Classical Module Finset

variable {H : Type} [AddCommGroup H] [Module ℂ H]
variable {I : Type} {L : I → End ℂ H}

/-- Only one joint eigenline is needed. Construct it by restricting to smaller
invariant subspaces, one commuting operator at a time. -/
lemma common_vector [FiniteDimensional ℂ H]
    (hc : ∀ i j x, L i (L j x) = L j (L i x))
    (s : Finset I) (p : Submodule ℂ H) (hp : p ≠ ⊥)
    (hi : ∀ i x, x ∈ p → L i x ∈ p) :
    ∃ x ∈ p, x ≠ 0 ∧ ∀ i ∈ s, ∃ z : ℂ, L i x = z • x := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff p).mp hp
    exact ⟨x, hx, hn, by simp⟩
  | @insert i s _ ih =>
    let _ := Submodule.nontrivial_iff_ne_bot.mpr hp
    let T : End ℂ p := (L i).restrict (hi i)
    obtain ⟨z, hz⟩ := T.exists_eigenvalue
    obtain ⟨y, hy⟩ := hz.exists_hasEigenvector
    let q := p ⊓ (L i).eigenspace z
    have hq : q ≠ ⊥ := by
      refine (Submodule.ne_bot_iff q).mpr ⟨y.val,
        ⟨y.property, End.mem_eigenspace_iff.mpr ?_⟩, ?_⟩
      · exact congrArg Subtype.val hy.apply_eq_smul
      · exact fun he => hy.2 (Subtype.ext he)
    have hqi : ∀ j x, x ∈ q → L j x ∈ q := by
      intro j x hx
      refine ⟨hi j x hx.1, End.mem_eigenspace_iff.mpr ?_⟩
      rw [hc i j, End.mem_eigenspace_iff.mp hx.2, map_smul]
    obtain ⟨x, hx, hn, hL⟩ := ih q hq hqi
    refine ⟨x, hx.1, hn, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨z, End.mem_eigenspace_iff.mp hx.2⟩
    · exact hL j hj

/-- Distinguishing any pair of joint eigenvectors by one operator is sufficient
for linear independence. The operator may depend on the pair. -/
lemma separate_independent [Fintype I] (v : I → H) (hn : ∀ i, v i ≠ 0)
    (hs : ∀ i j, i ≠ j → ∃ (T : End ℂ H) (z : I → ℂ),
      z i ≠ z j ∧ ∀ k, T (v k) = z k • v k) :
    LinearIndependent ℂ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  suffices hh : ∀ (s : Finset I) (c : I → ℂ), i ∉ s →
      c i • v i + ∑ j ∈ s, c j • v j = 0 → c i = 0 by
    exact hh (univ.erase i) g (notMem_erase i _) ((add_sum_erase _ _ (mem_univ i)).trans hg)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c _ he
    rw [sum_empty, add_zero] at he
    exact (smul_eq_zero.mp he).resolve_right (hn i)
  | @insert j s hj ih =>
    intro c his he
    have hij : i ≠ j := fun h => his (mem_insert.mpr (.inl h))
    have hi : i ∉ s := fun h => his (mem_insert.mpr (.inr h))
    obtain ⟨T, z, hz, hT⟩ := hs i j hij
    let F : End ℂ H := T - z j • LinearMap.id
    let d (k : I) := c k * (z k - z j)
    have hf (k : I) : F (c k • v k) = d k • v k := by
      rw [map_smul]
      change c k • (T (v k) - z j • v k) = _
      rw [hT, ← sub_smul, smul_smul]
    have he' := congrArg F he
    rw [map_add, map_sum, map_zero] at he'
    simp_rw [hf] at he'
    have hzj : d j = 0 := by simp [d]
    rw [sum_insert hj, hzj, zero_smul, zero_add] at he'
    exact (mul_eq_zero.mp (ih d hi he')).resolve_right (sub_ne_zero.mpr hz)

end SpectralMultiplicity
