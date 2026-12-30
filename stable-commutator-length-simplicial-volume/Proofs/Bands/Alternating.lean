module
public import Proofs.Bands.Route

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}

lemma reduced_route {w : Route I A} (h : Across i x w j y)
    (e : ∀ a ∈ w, wt a.arrows ∉ (φ a.side).range) :
    ∃ t : CoprodI.Word A, PushoutI.Reduced φ t ∧
      PushoutI.ofCoprodI (φ := φ) t.prod = value φ w ∧
      t.fstIdx ≠ some (!i) ∧ (w ≠ [] → t.fstIdx = some i) := by
  induction w generalizing i x with
  | nil => exact ⟨.empty,(fun _ hh => by cases hh),by simp,by simp [CoprodI.Word.fstIdx],by simp⟩
  | cons a w ih =>
    obtain ⟨rfl,rfl,ha⟩ := across_cons _ _ _ _ _ _ |>.mp h
    obtain ⟨t,ht,et,bt,_⟩ := ih ha (fun k hk => e k (mem_cons_of_mem _ hk))
    rw [Bool.not_not] at bt
    have ne : wt a.arrows ≠ 1 := fun he => e a mem_cons_self (by rw [he];exact Subgroup.one_mem _)
    refine ⟨CoprodI.Word.cons (wt a.arrows) t bt ne,?_,?_,?_,fun _ => rfl⟩
    · intro g hg
      rcases mem_cons.mp hg with rfl|hg
      · exact e a mem_cons_self
      exact ht g hg
    · rw [CoprodI.Word.prod_cons,map_mul,PushoutI.ofCoprodI_of,et];rfl
    · change some a.side ≠ some (!a.side)
      simp

lemma base_turn (hi : ∀ i, Injective (φ i)) {w : Route I A}
    (h : Across true x w i y) (hw : w ≠ [])
    (hv : value φ w ∈ (PushoutI.of (φ := φ) false).range) :
    ∃ a ∈ w, wt a.arrows ∈ (φ a.side).range := by
  by_contra! e
  obtain ⟨t,ht,et,bt,ft⟩ := reduced_route h e
  obtain ⟨z,hz⟩ := hv
  have hn := ft hw
  by_cases h : z ∈ (φ false).range
  · obtain ⟨b,rfl⟩ := h
    have eq := ht.eq_empty_of_mem_range hi ⟨b,by rw [et,← hz,PushoutI.of_apply_eq_base]⟩
    rw [eq] at hn
    cases hn
  have ne : z⁻¹ ≠ 1 := by
    intro he
    rw [inv_eq_one] at he
    exact h (he.symm ▸ (φ false).range.one_mem)
  let u := CoprodI.Word.cons (i := false) z⁻¹ t bt ne
  have hu : PushoutI.Reduced φ u := by
    intro g hg
    rcases mem_cons.mp hg with rfl|hg
    · exact mt (Subgroup.inv_mem_iff _).mp h
    exact ht _ hg
  have k := hu.eq_empty_of_mem_range hi (by
    unfold u
    rw [CoprodI.Word.prod_cons,map_mul,PushoutI.ofCoprodI_of,et,← hz,map_inv,inv_mul_cancel]
    exact Subgroup.one_mem _)
  have he : u.fstIdx = some false := rfl
  rw [k] at he
  cases he

lemma interior (hi : ∀ i, Injective (φ i)) (w : Route I A) (h : Across false x w true x)
    (hv : value φ w = 1) (hw : 1 < w.length) :
    ∃ (l : Route I A) (a b c : Run I A) (r : Route I A),
      w = l ++ a::b::c::r ∧ wt b.arrows ∈ (φ b.side).range := by
  obtain ⟨a,t,rfl⟩ := ne_nil_iff_exists_cons.mp (by intro h; simp [h] at hw : w ≠ [])
  have hn : t ≠ [] := by intro e; simp [e] at hw
  obtain ⟨m,c,hm⟩ : ∃ m c, t = m ++ [c] := ⟨_,_,(dropLast_append_getLast hn).symm⟩
  subst t
  rw [across_cons] at h
  obtain ⟨k,z,hm,hc⟩ := (across_append _ _ _ _ _ _).mp h.2.2
  simp only [across_cons,across_nil] at hc
  rw [← h.1] at hm
  have hc' : c.side = false := by simpa using hc.2.2.1
  have hne : m ≠ [] := by
    intro e; subst m
    have := hm.1
    rw [hc.1,hc'] at this
    contradiction
  have mem (a : Run I A) (ha : a.side = false) : place φ a ∈ (PushoutI.of (φ := φ) false).range := by
    unfold place;rw [← ha];exact ⟨_,rfl⟩
  have m0 : value φ m ∈ (PushoutI.of (φ := φ) false).range := by
    rw [value_cons,value_append,value_cons,value_nil,mul_one] at hv
    rw [show value φ m = (place φ a)⁻¹ * (place φ c)⁻¹ by
      rw [eq_mul_inv_iff_mul_eq,← mul_eq_one_iff_eq_inv]; exact mul_eq_one_comm.mp hv]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (mem _ h.1.symm)) (Subgroup.inv_mem _ (mem _ hc'))
  obtain ⟨b,hb,hb'⟩ := base_turn hi hm hne m0
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hb
  have hn : a::l ≠ [] := by simp
  obtain ⟨c',r',e⟩ := ne_nil_iff_exists_cons.mp (show r ++ [c] ≠ [] by simp)
  refine ⟨(a::l).dropLast,(a::l).getLast hn,b,c',r',?_,hb'⟩
  rw [show a::((l++b::r)++[c]) = (a::l)++b::(r++[c]) by simp,e]
  simpa only [append_assoc,cons_append,nil_append] using
    congrArg (fun t => t ++ b::c'::r') (dropLast_append_getLast hn).symm

end DiagonalAmalgam.Bands
