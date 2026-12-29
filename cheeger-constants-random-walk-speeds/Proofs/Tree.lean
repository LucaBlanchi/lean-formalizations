module
public import Proofs.Product
@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Classical

theorem costs (S F : Finset G) :
    cost S F + ∑ s ∈ S, inside s F = S.card * (F.card : ℝ) := by
  rw [cost,← sum_add_distrib]
  simp [add_comm (outside _ F),partition_edges]

theorem grow_tree (S : Finset G) (rev : ∀ s ∈ S, s*s = 1)
    (pos : ∀ F : Finset G, F.Nonempty → 0 < cost S F) (n : ℕ) :
    ∃ F : Finset G, F.card = n+1 ∧ 2 * (n : ℝ) ≤ ∑ s ∈ S, inside s F := by
  induction n with
  | zero =>
    exact ⟨{1},by simp,by simp; exact sum_nonneg fun s _ => by unfold inside; positivity⟩
  | succ n ih =>
    obtain ⟨F,c,h⟩ := ih
    obtain ⟨s,m,g,hg,hn⟩ : ∃ s ∈ S, ∃ g ∈ F, s*g ∉ F := by
      by_contra! hno
      have hp := pos F (card_pos.mp (by omega))
      apply hp.ne'
      refine sum_eq_zero fun s ms => ?_
      unfold outside
      rw [filter_false_of_mem (by intro g mg; exact not_not.mpr (hno s ms g mg))]
      simp
    let A := insert (s*g) F
    refine ⟨A,by rw [card_insert_of_notMem hn,c],?_⟩
    have big : inside s F + 2 ≤ inside s A := by
      let B := F.filter fun x => s*x ∈ F
      have nb : g ∉ B := fun hm => hn (mem_filter.mp hm).2
      have nb' : s*g ∉ insert g B := by
        intro he
        rcases mem_insert.mp he with e|e
        · exact hn (e.symm ▸ hg)
        exact hn (mem_filter.mp e).1
      have sub : insert (s*g) (insert g B) ⊆ A.filter fun x => s*x ∈ A := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact mem_filter.mpr ⟨mem_insert_self ..,by rw [← mul_assoc,rev s m,one_mul]; exact mem_insert_of_mem hg⟩
        rcases mem_insert.mp hx with rfl|hx
        · exact mem_filter.mpr ⟨mem_insert_of_mem hg,mem_insert_self ..⟩
        obtain ⟨hx,hx'⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_insert_of_mem hx,mem_insert_of_mem hx'⟩
      have le := card_le_card sub
      rw [card_insert_of_notMem nb',card_insert_of_notMem nb] at le
      change (B.card : ℝ) + 2 ≤ _
      unfold inside
      exact_mod_cast le
    have rest : ∑ t ∈ S.erase s, inside t F ≤ ∑ t ∈ S.erase s, inside t A := by
      refine sum_le_sum fun t _ => Nat.cast_le.mpr (card_le_card ?_)
      intro g mg
      obtain ⟨u,v⟩ := mem_filter.mp mg
      exact mem_filter.mpr ⟨mem_insert_of_mem u,mem_insert_of_mem v⟩
    rw [← add_sum_erase _ _ m] at h ⊢
    rw [Nat.cast_succ]; linarith

theorem tree_sharp {S : Finset G} (rev : ∀ s ∈ S, s*s = 1)
    (degree : 2 < S.card) (low : ∀ F, (S.card - (2 : ℝ)) * F.card ≤ cost S F) :
    Sharp S (S.card - 2) := by
  refine ⟨low,?_⟩
  intro ε pos
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / ε)
  obtain ⟨F,cf,hf⟩ := grow_tree S rev (fun F m => by
    refine lt_of_lt_of_le (mul_pos (sub_pos.mpr ?_) ?_) (low F)
    · exact_mod_cast degree
    exact_mod_cast card_pos.mpr m) n
  refine ⟨F,card_pos.mp (by omega),?_⟩
  have hh := costs S F
  rw [cf,Nat.cast_succ] at hh ⊢
  linarith [(div_lt_iff₀ pos).mp hn]
end Cheeger
