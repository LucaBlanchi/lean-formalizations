module
public import Proofs.Paired.Denominator

@[expose] public noncomputable section
namespace ProductVolume.Singular.Paired
open Function
open scoped Classical

open Finset
variable {I : Type*} [Fintype I]

lemma step (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (h : x ≠ 0) :
    ∃ (f : ℝ →+ ℝ) (n : I → ℕ) (c : ℝ), 0 < c ∧
      (∀ i, f (x i) = n i) ∧ (∀ i, c * f (x i) ≤ x i) ∧
      (univ.filter fun i => 0 < x i - c * f (x i)).card <
        (univ.filter fun i => 0 < x i).card := by
  let S := univ.filter fun i => 0 < x i
  have hn : S.Nonempty := by
    by_contra he
    apply h
    funext i
    exact (hx i).eq_or_lt.elim Eq.symm fun hi => (he ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩).elim
  obtain ⟨f,m,hm⟩ := positive_map (fun i : S => x i) fun i => (mem_filter.mp i.property).2
  have hpos (i) (hi : i ∈ S) : 0 < f (x i) := by
    rw [(hm ⟨i,hi⟩).2]
    exact_mod_cast (hm ⟨i,hi⟩).1
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun i => x i / f (x i)) hn
  let c := x j / f (x j)
  have hc : 0 < c := div_pos (mem_filter.mp hj).2 (hpos j hj)
  have hz (i) (hi : i ∉ S) : x i = 0 :=
    le_antisymm (le_of_not_gt fun e => hi (mem_filter.mpr ⟨mem_univ i,e⟩)) (hx i)
  refine ⟨f,fun i => if hi : i ∈ S then m ⟨i,hi⟩ else 0,c,hc,?_,?_,card_lt_card ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · simpa [hi] using (hm ⟨i,hi⟩).2
    · simp [hi,hz i hi]
  · intro i
    by_cases hi : i ∈ S
    · exact (le_div_iff₀ (hpos i hi)).mp (hmin i hi)
    · simp [hz i hi]
  · constructor
    · intro i hi
      by_contra he
      simp [hz i he] at hi
    · intro e
      have hh := (mem_filter.mp (e hj)).2
      simp [c,div_mul_cancel₀ _ (hpos j hj).ne'] at hh

/-- Finite nonnegative real weights are positive combinations of natural
weights, each obtained from the originals by one additive map. -/
theorem cone (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (P : (I → ℝ) → Prop)
    (zero : P 0) (add : ∀ u v c, 0 < c → P u → P v → P (fun i => u i + c * v i))
    (nat : ∀ (f : ℝ →+ ℝ) (n : I → ℕ), (∀ i, f (x i) = n i) → P (fun i => (n i : ℝ))) :
    P x := by
  by_cases h : x = 0
  · rwa [h]
  obtain ⟨f,n,c,hc,he,hl,hr⟩ := step x hx h
  have hi := cone (fun i => x i - c * f (x i)) (fun i => sub_nonneg.mpr (hl i)) P zero add
    (fun g m hm => nat (g.comp (AddMonoidHom.id ℝ - (AddMonoidHom.mulLeft c).comp f)) m hm)
  have e := add _ _ c hc hi (nat f n he)
  simpa only [← he, sub_add_cancel] using e
termination_by (univ.filter fun i => 0 < x i).card
decreasing_by exact hr

end ProductVolume.Singular.Paired
