module
public import Proofs.Bands.Peel

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}

structure Filling (φ : ∀ i, B →* A i) (x : I) (w : Route I A)
    (R : Word I B) (F : Sheets I A) : Prop where
  seams : ∀ a ∈ R, a.seam = false
  disks : ∀ j, Disks (F j)
  count : (F false).length + (F true).length = R.length + 1
  supply : ∀ j, stock j w ++ R.map (arc φ j) ~ (F j).flatten
  exits : ∀ j, tips j w ~ R.map (fun a => joint a j) ++ (if j then [] else [x])

lemma Filling.pull {w t : Route I A} {a : Arrow I B} {U F : Sheets I A} {R : Word I B}
    (h : Filling φ x t R F) (e : Step φ w t a U) :
    Filling φ x w (a::R) (fun j => U j ++ F j) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    rcases mem_cons.mp hb with rfl|hb
    · exact e.seam
    exact h.seams _ hb
  · intro j
    have d := h.disks j
    have c := e.disks j
    constructor
    · exact fun _ h => (mem_append.mp h).elim (c.1 _) (d.1 _)
    exact fun _ h => (mem_append.mp h).elim (c.2 _) (d.2 _)
  · have := h.count
    have := e.count
    simp only [length_append,length_cons];omega
  · intro j
    rw [map_cons,flatten_append]
    refine perm_middle.trans ?_
    have p := (e.supply j).append_right (R.map (arc φ j))
    rw [cons_append,append_assoc] at p
    exact p.trans ((h.supply j).append_left _)
  intro j
  rw [map_cons,cons_append]
  exact (e.exits j).trans ((h.exits j).cons _)

lemma fill (hi : ∀ i, Injective (φ i)) (w : Route I A)
    (h : Across false x w true x) (hv : value φ w = 1) (hs : standard φ w) :
    ∃ R F, Filling φ x w R F := by
  by_cases hn : 1 < w.length
  · obtain ⟨l,a,b,c,r,rfl,hb⟩ := interior hi w h hv hn
    obtain ⟨k,z,hl,hr⟩ := (across_append _ _ _ _ _ _).mp h
    obtain ⟨m,s,U,hm,he,eq,hf⟩ := peel_three a b c hr hb (hs _ (by simp))
    have sm : standard φ (l++m::r) := by
      intro g hg
      rcases mem_append.mp hg with e | e
      · exact hs _ (mem_append_left _ e)
      rcases mem_cons.mp e with rfl|e
      · exact he
      exact hs _ (by simp [e])
    have ev : value φ (l++m::r) = 1 := by
      have eh := congrArg (fun z => value φ l * (z * value φ r)) eq
      simp only [value_cons,value_nil,mul_one,mul_assoc] at eh
      simp only [value_append,value_cons] at hv ⊢
      exact eh.symm.trans hv
    obtain ⟨R,F,f⟩ := fill hi _ (hl.join hm) ev sm
    have step := hf.wrap l r
    simp only [append_assoc,cons_append,nil_append] at step
    exact ⟨_,_,f.pull step⟩
  cases w with
  | nil => simp at h
  | cons a t =>
    have : t = [] := by simpa using hn
    subst t
    rcases a with ⟨i,u,v,w,hw,pw⟩
    simp only [across_cons,across_nil] at h
    obtain ⟨rfl,rfl,_,rfl⟩ := h
    have e : wt w = 1 := (PushoutI.of_injective hi false) (by
      simpa [place] using hv)
    have goodw : good w := ⟨e,hs _ mem_cons_self (by change wt w ∈ (φ false).range;rw [e];exact Subgroup.one_mem _)⟩
    refine ⟨[],leaf false w,by simp,leaf_valid false w ⟨⟨_,hw⟩,goodw⟩,leaf_count _ _,?_,?_⟩
    · intro j;cases j <;> simp [takeSide,leaf]
    intro j;cases j <;> simp
termination_by w.length
decreasing_by simp_all only [length_append,length_cons]; omega

end DiagonalAmalgam.Bands
