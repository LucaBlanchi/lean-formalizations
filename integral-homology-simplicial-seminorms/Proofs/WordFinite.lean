module

public import Proofs.WordTwist
public import Proofs.AmalgamControl

@[expose] public section

namespace ZeroSeminorm.Words

open Digits Filter FiniteControl

noncomputable section

/-- Finite presentation gives a global splitting once a central extension
has split on sufficiently many products. Apply this to quotients of the
universal two-cocycle by successively larger finite spans. -/
theorem finite_two (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    (Homology G 1).FG := by
  classical
  have : Group.FG G := fp_fg
  let L : Filter (Finset (TwoQuot G)) := atTop
  let span (s : Finset (TwoQuot G)) := Submodule.span ℤ (s : Set (TwoQuot G))
  let p (s : Finset (TwoQuot G)) := (span s).mkQ
  let u (s : Finset (TwoQuot G)) (x : G) : Twist (p s) := ⟨x,0⟩
  let : ∀ s, Group (Twist (p s)) := fun s => inferInstanceAs (Group (Twist (p s)))
  have h : Local L u := by
    intro x y
    filter_upwards [eventually_ge_atTop ({quotientMap G 2 (cell x y)} : Finset (TwoQuot G))] with s hs
    apply Twist.ext
    · rfl
    · change 0 = (0 + 0 + co (p s) x y)
      rw [zero_add,zero_add]
      exact ((Submodule.Quotient.mk_eq_zero _).mpr
        (show quotientMap G 2 (cell x y) ∈ span s from
          Submodule.subset_span (hs (Finset.mem_singleton_self _)))).symm
  obtain ⟨g,hg⟩ := of_fp L u h
  have h' : ∀ᶠ s in L, ∀ x : G, project (p s) (g s x) = x := by
    apply agree (f:=fun s => (project (p s)).comp (g s)) (g:=fun _ => MonoidHom.id G)
    intro x
    filter_upwards [hg x] with s hs
    rw [MonoidHom.comp_apply,hs];rfl
  obtain ⟨s,hs⟩ := h'.exists
  refine (Submodule.fg_span s.finite_toSet).of_le ?_
  intro z hz
  exact (Submodule.Quotient.mk_eq_zero _).mp (silent (p s) (g s) hs hz)

theorem one_primitive {G M : Type} [Group G] [AddCommGroup M]
    (f : Chains ℤ G 1 →ₗ[ℤ] M) (h : ∀ x y, f (lower G ℤ 1 (cell x y)) = 0)
    (x y : G) : f (edge (x*y)) = f (edge x) + f (edge y) := by
  have e := h x y
  rw [cell_boundary,map_add,map_sub] at e
  apply sub_eq_zero.mp
  rw [← neg_eq_zero]
  convert e using 1
  abel

theorem finite_one (G : Type) [Group G] [Group.FG G] : (Homology G 0).FG := by
  obtain ⟨S,hS,hf⟩ := Group.fg_iff.mp ‹Group.FG G›
  let v := quotientMap G 1
  let W := Submodule.span ℤ ((v ∘ edge) '' S)
  have H (x y : G) := one_primitive v (fun _ _ => quotient_bd _) x y
  have h : v (edge 1) = 0 := by simpa using H 1 1
  have g (a : G) : v (edge a) ∈ W := by
    have ha : a ∈ Subgroup.closure S := by rw [hS];trivial
    induction ha using Subgroup.closure_induction with
    | mem a ha => exact Submodule.subset_span ⟨a,ha,rfl⟩
    | one => exact h ▸ W.zero_mem
    | mul a b _ _ ha hb => rw [H];exact W.add_mem ha hb
    | inv a _ ha =>
      have he : v (edge a⁻¹) = -v (edge a) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← H,inv_mul_cancel,h]
      rw [he];exact W.neg_mem ha
  have R (z : Chains ℤ G 1) : v z ∈ W := by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero];exact W.zero_mem
    | add x y hx hy => rw [map_add]; exact W.add_mem hx hy
    | single x c =>
      rw [show Finsupp.single x c = c • Finsupp.single x (1:ℤ) by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,← edge_single]
      exact W.smul_mem _ (g _)
  refine (Submodule.fg_span (hf.image (v ∘ edge))).of_le ?_
  rintro z ⟨x,_,rfl⟩
  exact R x

end
end ZeroSeminorm.Words
