module

public import Proofs.Marked

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {E : Type} [Group E] {n : ℕ} {f : C E (n+3)}

def marked (M : Subgroup E) (f : C E n) :=
  ∀ t a, (∀ k, k ≠ a → t k ∈ M) → f t = 0

def extend (f : C E (n+3)) := corrected (treeSum f)

theorem marked_edge (ha : alt f) (hi : invariant f)
    {M : Subgroup E} (hm : marked M f) (b : Bool) :
    marked (M.map (inc b)) (treeSum f) := by
  intro t a ht
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  apply mul_eq_zero_of_right
  by_cases hv : v = vertex b 1
  · subst v
    obtain ⟨z,hz⟩ := vertex_view b (1:Double E)
    have h : view (vertex b 1) ∘ t = fun k => z * (proj b ∘ t) k := by
      funext k
      simp [hz]
    rw [h,hi]
    refine hm _ a (fun k hk => ?_)
    obtain ⟨x,hx,hx'⟩ := ht k hk
    rw [Function.comp_apply,← hx',proj_inc];exact hx
  obtain ⟨i,j,h₁,h₂,hne⟩ := avoid_two [a] (by simp)
  obtain ⟨x,_,hx⟩ := ht i (by simpa using h₁)
  obtain ⟨y,_,hy⟩ := ht j (by simpa using h₂)
  by_contra hn
  exact hne (ha.no_repeat _ hn (show view v (t i) = view v (t j) by
    rw [← hx,← hy,edge_constant hv,edge_constant hv]))

theorem marked_extension (hn : 1 ≤ n) (ha : alt f) (hi : invariant f)
    {M : Subgroup E} (hm : marked M f) :
    marked (M.map (embedding E)) (extend f) := by
  intro t a ht
  have hh (i : I) (b : Bool) : treeSum f (pr i b ∘ t) = 0 := by
    apply marked_edge ha hi hm b _ a
    intro k hk
    obtain ⟨x,hx,hx'⟩ := ht k hk
    exact ⟨x,hx,congrArg (pr i b) hx'⟩
  have hβ (i : I) (k) : beta i (treeSum f) (face t k) = 0 := by
    apply beta_marked hn ha hi
    intro x y he
    have hg (j) (hj : k.succAbove j ≠ a) : face t k j ∈ (embedding E).range := by
      obtain ⟨m,_,hm⟩ := ht _ hj
      exact ⟨m,hm⟩
    by_cases h : k.succAbove x = a
    · exact .inr (hg y (fun h' => he (Fin.succAbove_right_injective (h.trans h'.symm))))
    exact .inl (hg x h)
  simp [extend,corrected,raw,d,hh,hβ]

theorem restrict_extension (hn : 1 ≤ n) (ha : alt f) (hi : invariant f) (t : Fin (n+3) → E) :
    extend f (embedding E ∘ t) = f t := by
  have h (i : I) : raw i (treeSum f) (embedding E ∘ t) = 2 * f t := by
    change treeSum f (inc false ∘ t) - treeSum f (inc true ∘ t) = _
    rw [on_edge (by omega) ha hi,on_edge (by omega) ha hi]
    simp [orientation];ring
  have hβ (i : I) (a) : beta i (treeSum f) (face (embedding E ∘ t) a) = 0 :=
    beta_marked hn ha hi i (fun x _ _ => .inl ⟨_,rfl⟩)
  unfold extend corrected
  simp only [h,d,hβ,mul_zero,sum_const_zero,sub_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [I];ring

end
end ZeroSeminorm.Diagonal
