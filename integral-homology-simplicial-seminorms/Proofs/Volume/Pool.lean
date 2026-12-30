module
public import Proofs.WordGenerators

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Words Digits Primrec
open scoped Classical
variable {G : Type} [Group G]

def small (s : Finset Atom) (x : Expr) := (∀ a ∈ x.1, a ∈ s) ∧ (∀ a ∈ x.2, a ∈ s)

lemma small_pr (s : Finset Atom) : PrimrecPred (small s) := by
  have p := (finite_test s.finite_toSet).forall_mem_list
  exact (p.comp fst).and (p.comp snd)

def pool (A : Names G) (s : Finset Atom) : AddSubgroup (TwoQuot G) where
  carrier := {z | ∃ e, small s e ∧ quotientMap G 2 (value A 2 e) = z}
  zero_mem' := ⟨([],[]),by simp [small],by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨plus x y,?_,by rw [value_plus,map_add]⟩
    simp only [small,plus,List.forall_mem_append] at *
    tauto
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨opp x,⟨hx.2,hx.1⟩,by rw [value_opp,map_neg]⟩

lemma pool_fg [Group.IsFinitelyPresented G] (A : Names G) :
    ∃ s : Finset Atom, ∀ z : Chains ℤ G 2, lower G ℤ 1 z = 0 →
      ∃ x : Expr, small s x ∧ ∃ y : Expr, z = lower G ℤ 2 (value A 3 y) + value A 2 x := by
  obtain ⟨T,hT⟩ := finite_two G
  have reps (t : TwoQuot G) : ∃ v, quotientMap G 2 (value A 2 v) = t := by
    obtain ⟨z,rfl⟩ := (LinearMap.range (lower G ℤ 2)).mkQ_surjective t
    obtain ⟨v,rfl⟩ := (necessity A).2.2.2 2 z
    exact ⟨v,rfl⟩
  choose v hv using reps
  let s := T.biUnion fun t => ((v t).1 ++ (v t).2).toFinset
  have h : Homology G 1 ≤ (pool A s).toIntSubmodule := by
    rw [← hT]
    refine Submodule.span_le.mpr ?_
    intro t ht
    refine ⟨v t,⟨?_,?_⟩,hv t⟩
    · exact fun a ha => Finset.mem_biUnion.mpr ⟨t,ht,List.mem_toFinset.mpr (List.mem_append_left _ ha)⟩
    exact fun a ha => Finset.mem_biUnion.mpr ⟨t,ht,List.mem_toFinset.mpr (List.mem_append_right _ ha)⟩
  refine ⟨s,fun z hz => ?_⟩
  have hq : quotientMap G 2 z ∈ Homology G 1 := ⟨z,hz,rfl⟩
  obtain ⟨x,hx,he⟩ := h hq
  have hz' : quotientMap G 2 (z - value A 2 x) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz'
  obtain ⟨y,rfl⟩ := (necessity A).2.2.2 3 w
  exact ⟨x,hx,y,by rw [hw,sub_add_cancel]⟩

end ZeroSeminorm.Vol
