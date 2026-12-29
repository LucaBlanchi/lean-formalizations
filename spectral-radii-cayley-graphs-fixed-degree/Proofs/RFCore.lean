module
public import Proofs.Act
public import Proofs.FreeTop
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.ZMod.Basic

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

variable {H : Type} [Group H]

omit [Fintype I] in
theorem small_id (S : I → G) (l : List I) :
    (l.map (small S)).prod = 1 ↔ (l.map S).prod = 1 := by
  let f := (Subgroup.closure (range S)).subtype
  rw [← (show Injective f from Subtype.val_injective).eq_iff,map_one,map_list_prod,List.map_map]
  rfl

omit [Fintype I] in
theorem rev_prod {S : I → H} (hs : ∀ i, S i * S i = 1) (w : List I) :
    (w.reverse.map S).prod = (w.map S).prod⁻¹ := by
  induction w with
  | nil => simp
  | cons i l ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,ih]
    simp [inv_eq_of_mul_eq_one_right (hs i)]

omit [Fintype I] in
theorem lift_mark {T : I → H} (hm : Mark S) (hs : ∀ i, T i * T i = 1)
    (ht : ∀ w : List I, (w.map S).prod = 1 → (w.map T).prod = 1) :
    ∃ f : G →* H, ∀ w : List I, f (w.map S).prod = (w.map T).prod := by
  choose wd he using hm.word
  let F (g : G) := ((wd g).map T).prod
  have hw (w : List I) : F (w.map S).prod = (w.map T).prod := by
    let l := wd (w.map S).prod
    have e : ((l ++ w.reverse).map S).prod = 1 := by
      rw [List.map_append,List.prod_append,rev_prod hm.square,show (l.map S).prod = _ from he _,mul_inv_cancel]
    have h := ht _ e
    rw [List.map_append,List.prod_append,rev_prod hs,mul_inv_eq_one] at h
    exact h
  refine ⟨⟨⟨F,hw []⟩,fun a b => ?_⟩,hw⟩
  have hh := hw (wd a ++ wd b)
  rw [List.map_append,List.prod_append,he,he,List.map_append,List.prod_append] at hh
  exact hh

def Detect (G : Type) [Group G] (P : ∀ (H : Type) [Group H], (G →* H) → Prop) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : G →* H), P H f

theorem finite_test [Group.ResiduallyFinite G] (x : G) (hx : x ≠ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : G →* H), f x ≠ 1 := by
  obtain ⟨N,hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem x hx
  exact ⟨G ⧸ N.toSubgroup,inferInstance,inferInstance,QuotientGroup.mk' N.toSubgroup,
    fun he => hN ((QuotientGroup.eq_one_iff _).mp he)⟩

theorem product_tests {A : Type} (s : Set A) (hs : s.Finite)
    (P : A → G → Prop)
    (h : ∀ a ∈ s, ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : G →* H),
      ∀ g, P a g → f g ≠ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : G →* H), ∀ a ∈ s, ∀ g, P a g → f g ≠ 1 := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,1,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨X,_,_,f,hf⟩ := h a (by simp)
    obtain ⟨Y,_,_,g,hg⟩ := ih (fun i hi => h i (by simp [hi]))
    refine ⟨X × Y,inferInstance,inferInstance,f.prod g,?_⟩
    rintro i hi x hx he
    rcases hi with rfl|hi
    · exact hf x hx (congrArg Prod.fst he)
    · exact hg i hi x hx (congrArg Prod.snd he)

theorem simultaneous [Group.ResiduallyFinite G] (s : Set G) (hs : s.Finite) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : G →* H), ∀ x ∈ s, x ≠ 1 → f x ≠ 1 := by
  obtain ⟨H,_,_,f,hf⟩ := product_tests s hs (fun a x => x = a ∧ x ≠ 1) (by
    intro a _
    by_cases ha : a = 1
    · exact ⟨Unit,inferInstance,inferInstance,1,by simp [ha]⟩
    obtain ⟨H,_,_,f,hf⟩ := finite_test a ha
    exact ⟨H,inferInstance,inferInstance,f,by rintro _ ⟨rfl,_⟩;assumption⟩)
  exact ⟨H,inferInstance,inferInstance,f,fun x hx he => hf x hx x ⟨rfl,he⟩⟩

theorem finite_inj [Group.ResiduallyFinite G] (s : Set G) (hs : s.Finite) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : G →* H), InjOn f s := by
  obtain ⟨H,_,_,f,hf⟩ := simultaneous _ ((hs.prod hs).image fun p => p.1⁻¹*p.2)
  refine ⟨H,inferInstance,inferInstance,f,?_⟩
  intro x hx y hy he
  by_contra hn
  exact hf (x⁻¹*y) ⟨(x,y),⟨hx,hy⟩,rfl⟩ (fun e => hn (eq_of_inv_mul_eq_one e))
    (by simp [he])

end
end SpectralRadii.Walk
