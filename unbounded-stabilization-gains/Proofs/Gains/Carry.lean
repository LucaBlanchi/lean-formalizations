module

public import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Carry equal binary powers while retaining the original terms in each
fiber. No path moves down, and the number of carries bounds its rise. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β] [Inhabited β]
    {S : Finset α} {T : Finset β} {f : α → ℕ} {g : β → ℕ}

lemma merge_sum {x y : α} (p : x ∈ S) (q : y ∈ S) (d : x ≠ y)
    (e : f x = f y) (a : α → ℕ) (u : a x = a y) :
    ∑ i ∈ S, a i * 2^f i =
      ∑ i ∈ S.erase y, a i * 2^(if i=x then f i+1 else f i) := by
  have h := mem_erase.mpr ⟨d,p⟩
  let A (i : α) := a i * 2^f i
  let B (i : α) := a i * 2^(if i=x then f i+1 else f i)
  have old : ∑ i ∈ (S.erase y).erase x, A i = ∑ i ∈ (S.erase y).erase x, B i := by
    refine sum_congr rfl fun i hi => ?_
    simp [A,B,(mem_erase.mp hi).1]
  change ∑ i ∈ S, A i = ∑ i ∈ S.erase y, B i
  rw [←add_sum_erase _ A q,←add_sum_erase _ A h,←add_sum_erase _ B h,old]
  simp [A,B,e,u,pow_succ]
  ring

lemma injective_carry (hf : Set.InjOn f S) (hg : Set.InjOn g T)
    (e : ∑ i ∈ S, 2^f i = ∑ j ∈ T, 2^g j) :
    ∃ l : α → β, (∀ i ∈ S, l i ∈ T ∧ f i ≤ g (l i) ∧ g (l i) ≤ f i + S.card) ∧
      ∀ j ∈ T, (∑ i ∈ S, if l i=j then 2^f i else 0) = 2^g j := by
  classical
  have eq : S.image f = T.image g := by
    apply Finset.geomSum_injective (show 2 ≤ 2 from le_rfl)
    dsimp only
    rw [sum_image hf,sum_image hg,e]
  have point (i : α) : ∃ j : β, i ∈ S → j ∈ T ∧ g j = f i := by
    by_cases h : i ∈ S
    · obtain ⟨j,hj,hf⟩ := mem_image.mp (eq ▸ mem_image_of_mem f h : f i ∈ T.image g)
      exact ⟨j,fun _ => ⟨hj,hf⟩⟩
    exact ⟨default,fun u => (h u).elim⟩
  choose l hl using point
  refine ⟨l,fun i hi => ⟨(hl i hi).1,by rw [(hl i hi).2],by rw [(hl i hi).2];omega⟩,?_⟩
  intro j hj
  obtain ⟨i,hi,e⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem g hj : g j ∈ S.image f)
  rw [sum_eq_single_of_mem i hi]
  · have u := hg (hl i hi).1 hj ((hl i hi).2.trans e)
    rw [ite_eq_left u,e]
  intro k hk ne
  exact ite_eq_right (fun v => ne (hf hk hi ((hl k hk).2.symm.trans (by rw [v,e]))))

lemma carry (hg : Set.InjOn g T) (e : ∑ i ∈ S, 2^f i = ∑ j ∈ T, 2^g j) :
    ∃ l : α → β, (∀ i ∈ S, l i ∈ T ∧ f i ≤ g (l i) ∧ g (l i) ≤ f i + S.card) ∧
      ∀ j ∈ T, (∑ i ∈ S, if l i=j then 2^f i else 0) = 2^g j := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases hf : Set.InjOn f S
    · exact injective_carry hf hg e
    unfold Set.InjOn at hf
    push Not at hf
    obtain ⟨x,p,y,q,u,d⟩ := hf
    let F (i : α) := if i=x then f i+1 else f i
    have z : ∑ i ∈ S.erase y, 2^F i = ∑ j ∈ T, 2^g j := by
      rw [←e]
      simpa [F] using (merge_sum p q d u (fun _ => 1) rfl).symm
    obtain ⟨l,m,h⟩ := ih _ (erase_ssubset q) z
    let L (i : α) := if i=y then l x else l i
    have hx : x ∈ S.erase y := mem_erase.mpr ⟨d,p⟩
    have sz := card_erase_add_one q
    refine ⟨L,?_,?_⟩
    · intro i hi
      by_cases r : i=y
      · subst i
        have := m x hx
        simp only [F,ite_true] at this
        simp only [L,ite_true]
        exact ⟨this.1,by omega,by omega⟩
      have := m i (mem_erase.mpr ⟨r,hi⟩)
      simp only [L,ite_eq_right r]
      unfold F at this
      split at this <;> exact ⟨this.1,by omega,by omega⟩
    intro j hj
    let a (i : α) : ℕ := if L i=j then 1 else 0
    have he := merge_sum p q d u a (by simp [a,L,d])
    rw [←h j hj]
    calc
      _ = ∑ i ∈ S, a i * 2^f i := by simp [a,ite_mul]
      _ = _ := he
      _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        simp [a,L,F,(mem_erase.mp hi).1,ite_mul]
        split_ifs <;> rfl

end ChainLengths.Gains
