module

public import Mathlib.Data.Set.Card
public import Matrices.FlagPrimarySupport

@[expose] public section


namespace Matrices
open Polynomial Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {A : Module.End K V} {f g : K[X]}

theorem binary_invariant_spaces (hf : Irreducible f) (hg : Irreducible g)
    (hc : IsCoprime f g) (ha : A.charpoly = f*g) (W : Submodule K V)
    (hw : ∀ x ∈ W, A x ∈ W) :
    W = ⊥ ∨ W = ker (aeval A f) ∨ W = ker (aeval A g) ∨ W = ⊤ := by
  let P := ker (aeval A f)
  let Q := ker (aeval A g)
  have he : aeval (A.restrict hw) (f*g) = 0 := by
    ext x
    rw [restrict_aeval_apply,← ha, LinearMap.aeval_self_charpoly]
    rfl
  have hh (U : Submodule K V) (hp : P ≤ W → P ≤ U) (hq : Q ≤ W → Q ≤ U) : W ≤ U := by
    have hu : ker (aeval (A.restrict hw) (f*g)) ≤ U.comap W.subtype := by
      rw [← sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ hc]
      refine sup_le ?_ ?_
      · intro x hx
        have hx' : (x : V) ∈ P := by
          unfold P
          rw [mem_ker, ← restrict_aeval_apply hw, mem_ker.mp hx]
          rfl
        change (x : V) ∈ U
        by_cases hn : (x : V) = 0
        · rw [hn]; exact U.zero_mem
        exact hp (primary_meet_full A W hw _ hf (primary_kernel_finrank hc ha) x.property hx' hn) hx'
      · intro x hx
        have hx' : (x : V) ∈ Q := by
          unfold Q
          rw [mem_ker, ← restrict_aeval_apply hw, mem_ker.mp hx]
          rfl
        change (x : V) ∈ U
        by_cases hn : (x : V) = 0
        · rw [hn]; exact U.zero_mem
        exact hq (primary_meet_full A W hw _ hg (primary_kernel_finrank hc.symm
          (ha.trans (mul_comm _ _))) x.property hx' hn) hx'
    rw [he, ker_zero] at hu
    exact fun x hx => hu (show (⟨x,hx⟩ : W) ∈ (⊤ : Submodule K W) from Submodule.mem_top)
  by_cases hp : P ≤ W
  · by_cases hq : Q ≤ W
    · have htop : P ⊔ Q = ⊤ := by
        unfold P Q
        rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime A hc,← ha,LinearMap.aeval_self_charpoly,ker_zero]
      exact Or.inr (Or.inr (Or.inr (top_unique (htop.symm.le.trans (sup_le hp hq)))))
    · exact Or.inr (Or.inl (le_antisymm (hh P (fun _ => le_rfl) (fun h => (hq h).elim)) hp))
  by_cases hq : Q ≤ W
  · exact Or.inr (Or.inr (Or.inl (le_antisymm (hh Q (fun h => (hp h).elim) (fun _ => le_rfl)) hq)))
  exact Or.inl (bot_unique (hh ⊥ (fun h => (hp h).elim) (fun h => (hq h).elim)))

theorem binary_plane_iff (hf : Irreducible f) (hg : Irreducible g)
    (hc : IsCoprime f g) (ha : A.charpoly = f*g) (hd : f.natDegree = 2)
    (hl : 2 ≤ g.natDegree) (W : Submodule K V) :
    (finrank K W = 2 ∧ ∀ x ∈ W, A x ∈ W) ↔
      W = ker (aeval A f) ∨ g.natDegree = 2 ∧ W = ker (aeval A g) := by
  have hp := primary_kernel_finrank hc ha
  have hq := primary_kernel_finrank hc.symm (ha.trans (mul_comm _ _))
  constructor
  · rintro ⟨hw,hm⟩
    rcases binary_invariant_spaces hf hg hc ha W hm with h|h|h|h
    · rw [h,finrank_bot] at hw; omega
    · exact Or.inl h
    · exact Or.inr ⟨hq.symm.trans (h ▸ hw),h⟩
    · rw [h,finrank_top,← LinearMap.charpoly_natDegree A,ha,natDegree_mul hf.ne_zero hg.ne_zero] at hw
      omega
  · rintro (rfl|⟨hg',rfl⟩)
    · exact ⟨hp.trans hd,maps_ker_aeval A f⟩
    · exact ⟨hq.trans hg',maps_ker_aeval A g⟩

theorem binary_plane_count (hf : Irreducible f) (hg : Irreducible g)
    (hc : IsCoprime f g) (ha : A.charpoly = f*g) (hd : f.natDegree = 2)
    (hl : 2 ≤ g.natDegree) :
    {W : Submodule K V | finrank K W = 2 ∧ ∀ x ∈ W, A x ∈ W}.ncard =
      if g.natDegree = 2 then 2 else 1 := by
  let P := ker (aeval A f)
  let Q := ker (aeval A g)
  have he : P ≠ Q := by
    intro he
    have hh : Disjoint P Q := disjoint_ker_aeval_of_isCoprime A hc
    rw [← he, disjoint_self] at hh
    have hdim : finrank K P = 2 := (primary_kernel_finrank hc ha).trans hd
    rw [hh,finrank_bot] at hdim
    omega
  by_cases h : g.natDegree = 2
  · rw [ite_eq_left h,show {W : Submodule K V | finrank K W = 2 ∧ ∀ x ∈ W, A x ∈ W} = {P,Q} by
      ext W
      simp only [Set.mem_ofPred, binary_plane_iff hf hg hc ha hd hl, h, true_and,
        Set.mem_insert_iff,Set.mem_singleton_iff,P,Q]]
    exact Set.ncard_pair he
  · rw [ite_eq_right h,show {W : Submodule K V | finrank K W = 2 ∧ ∀ x ∈ W, A x ∈ W} = {P} by
      ext W
      simp only [Set.mem_ofPred,binary_plane_iff hf hg hc ha hd hl,h,false_and,or_false,
        Set.mem_singleton_iff,P]]
    exact Set.ncard_singleton _

end Matrices
