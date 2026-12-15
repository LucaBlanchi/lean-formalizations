module

public import Matrices.FlagPrimarySupport
public import Matrices.FlagEndpoints
public import Matrices.Patterns
public import Mathlib.Data.Fintype.Perm

@[expose] public section


namespace Matrices
open Polynomial Module LinearMap

variable {n r : ℕ}

theorem primary_flag_perm {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Module.End K V) (f : Fin r → K[X])
    (hc : Pairwise fun i j => IsCoprime (f i) (f j))
    (hi : ∀ i, Irreducible (f i)) (ha : A.charpoly = ∏ i, f i)
    (P : Fin (r+1) → Submodule K V) (hm : Monotone P)
    (hs : ∀ i : Fin r, P i.castSucc < P i.succ)
    (hp : ∀ i, ∀ x ∈ P i, A x ∈ P i) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i j, ker (aeval A (f (σ i))) ≤ P j ↔ i.succ ≤ j := by
  have hex (i : Fin r) : ∃ k, ker (aeval A (f k)) ≤ P i.succ ∧
      ¬ker (aeval A (f k)) ≤ P i.castSucc := by
    by_contra! h
    exact (hs i).not_ge (primary_support_le A f hc hi ha _ _ (hp i.succ) h)
  choose g hg hn using hex
  have hne (i j : Fin r) (h : i < j) : g i ≠ g j := by
    intro he
    apply hn j
    rw [← he]
    exact (hg i).trans (hm (Fin.succ_le_castSucc_iff.mpr h))
  have hi' : Function.Injective g := fun i j h =>
    le_antisymm (le_of_not_gt fun h' => hne _ _ h' h.symm)
      (le_of_not_gt fun h' => hne _ _ h' h)
  refine ⟨Equiv.ofBijective g hi'.bijective_of_finite, fun i j => ⟨?_,?_⟩⟩
  · intro h
    by_contra! hh
    exact hn i (h.trans (hm (show j ≤ i.castSucc from Nat.le_of_lt_succ hh)))
  · intro h
    exact (hg i).trans (hm h)

theorem invariant_flag_multiplicity {m : Fin (r+1) → ℕ} (hm : ∀ i, 0 < m i)
    (hn : ∑ i, m i = n) (A : Mat n) (ha : HasPattern m A.charpoly true)
    (s : Finset (Fin r → RatSpace n)) (hs : ∀ F ∈ s, flagSteps m ⊥ F ∧
      ∀ i, (F i).map A.toLin' ≤ F i) :
    s.card ≤ (r+1).factorial := by
  classical
  obtain ⟨f,hf,hc,h⟩ := ha
  have hi (i) := (hf i).2.2 rfl
  have he : A.toLin'.charpoly = ∏ i, f i := by rw [Matrix.charpoly_toLin',h]
  have hp (F : s) (i : Fin (r+2)) : ∀ x ∈ flagEndpoints F.val i, A.toLin' x ∈ flagEndpoints F.val i := by
    cases i using Fin.lastCases with
    | last => simp
    | cast i =>
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        rw [flagEndpoints_inner]
        exact fun x hx => (hs F F.property).2 i ⟨x,hx,rfl⟩
  have hm' (F : s) := flagEndpoints_monotone F.val (hs F F.property).1
  have hlt (F : s) (i : Fin (r+1)) :
      flagEndpoints F.val i.castSucc < flagEndpoints F.val i.succ := by
    apply lt_of_le_of_ne (hm' F i.castSucc_lt_succ.le)
    intro heq
    have hh := flagEndpoints_rank F.val (hs F F.property).1 hn i
    rw [heq] at hh
    have := hm i
    omega
  choose σ hσ using fun F : s => primary_flag_perm A.toLin' f hc hi he _ (hm' F) (hlt F) (hp F)
  have hle (F G : s) (heq : σ F = σ G) (j : Fin (r+2)) :
      flagEndpoints F.val j ≤ flagEndpoints G.val j := by
    apply primary_support_le A.toLin' f hc hi he _ _ (hp F j)
    intro k hk
    obtain ⟨i,rfl⟩ := (σ F).surjective k
    rw [heq]
    exact (hσ G i j).mpr ((hσ F i j).mp hk)
  have hinj : Function.Injective σ := by
    intro F G heq
    exact Subtype.ext (flagEndpoints_injective (funext fun j =>
      le_antisymm (hle F G heq j) (hle G F heq.symm j)))
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective σ hinj

end Matrices
