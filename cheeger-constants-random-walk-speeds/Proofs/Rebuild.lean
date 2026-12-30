module

public import Proofs.Labels

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

variable {α ι H L : Type} [Group H] [Group L] {b : ι → H}
variable [Fintype α] [Fintype ι] {g : α → L}
variable {u v : List (Step α ι)}

lemma local_optimal (hs : Sym b)
    (len : v.length = wordCost (act b g) u) (same : val (act b g) v = val (act b g) u) (y : H) :
    (localWord b y 1 v).length ≤ (localWord b y 1 u).length := by
  by_cases e : y ∈ foot b 1 (road v)
  · obtain ⟨w,hw,q,a,c⟩ := edit b y y v hs .nil e (localWord b y 1 u)
    have h : val (act b g) w = val (act b g) v := by
      refine (same_iff ..).mpr ⟨q,fun z => ?_,a⟩
      rw [c]; split
      next eq => subst z; exact (((same_iff ..).mp same).2.1 y).symm
      rfl
    have := size_le_of_eq (h.trans same)
    omega
  rw [(absent b y 1 v e).1]; simp

/-- Apply a finite family of disjoint local changes to a representative.
A change starts at an obligatory vertex, or at the very site being
modified if it is already used by the representative. -/
theorem rebuild (hs : Sym b) (S : Finset H) (q : H → ℝ)
    (fin : finish b 1 (road v) = finish b 1 (road u))
    (bitsEq : ∀ z, markBit b z 1 v = markBit b z 1 u)
    (off : ∀ z ∉ S, val g (localWord b z 1 v) = val g (localWord b z 1 u))
    (changeAt : ∀ z ∈ S, ∃ (r : List α) (n : ℕ) (x : H),
      Link b z x n ∧
      (x = finish b 1 (road u) ∨ markBit b x 1 u ≠ 1 ∨ (x = z ∧ localWord b z 1 v ≠ [])) ∧
      val g r = val g (localWord b z 1 u) ∧
      (r.length : ℝ) + 2*n ≤ (localWord b z 1 v).length + q z) :
    (wordCost (act b g) u : ℝ) ≤ v.length + ∑ z ∈ S, q z := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
    have h := size_le_of_eq ((same_iff b v u g).mpr ⟨fin,fun z => off z (notMem_empty _),bitsEq⟩)
    simpa using (Nat.cast_le.mpr h : (wordCost (act b g) u : ℝ) ≤ v.length)
  | insert y S hy ih =>
    obtain ⟨r,n,x,p,anchor,t,hq⟩ := changeAt y (mem_insert_self ..)
    have hx : x ∈ foot b 1 (road v) := by
      rcases anchor with e|e|⟨rfl,e⟩
      · rw [e,← fin]; exact finish_mem ..
      · exact by_contra fun h => e ((bitsEq x).symm.trans (absent b x 1 v h).2)
      exact by_contra fun h => e (absent b _ 1 v h).1
    obtain ⟨w,hw,d,a,c⟩ := edit b y x v hs p hx r
    have off' (z : H) (hz : z ∉ S) :
        val g (localWord b z 1 w) = val g (localWord b z 1 u) := by
      rw [c]
      split
      next e => subst z; exact t
      next e => exact off z (by simp [hz,e])
    have e (z) (hz : z ∈ S) : localWord b z 1 w = localWord b z 1 v := by
      rw [c,ite_eq_right (show z ≠ y from fun e => hy (e ▸ hz))]
    specialize ih (d.trans fin) (fun z => (a z).trans (bitsEq z)) off' (fun z hz => by
      rw [e z hz]; exact changeAt z (mem_insert_of_mem hz))
    rw [sum_insert hy]
    have eq : (w.length : ℝ) + (localWord b y 1 v).length =
        v.length + (r.length:ℝ) + 2*n := by exact_mod_cast hw
    linarith

variable {C : Type} [Fintype C] [Lane C] {R T : Rules C} {a c : List (Step (Token C) ι)}
theorem cost_mono (incl : R ⊆ T) (b : ι → H) (u : List (Step (Token C) ι)) :
    wordCost (act b (letter T)) u ≤ wordCost (act b (letter R)) u := by
  obtain ⟨v,hv,h⟩ := shortest (act b (letter R)) u
  obtain ⟨fin,e,bitsEq⟩ := (same_iff ..).mp h
  have t : val (act b (letter T)) v = val (act b (letter T)) u := by
    refine (same_iff ..).mpr ⟨fin,fun z => ?_,bitsEq⟩
    rw [← letter_map incl,← letter_map incl,e]
  exact (size_le_of_eq t).trans_eq hv

def penalty (b : ι → H) (R T : Rules C) (s : List (Option ι)) (u : List (Step (Token C) ι))
    (y : H) : ℝ :=
  if Bad R T (localWord b y 1 u) then
    (holds b y 1 s : ℝ) + 2 * detour b (finish b 1 s) (fun z => markBit b z 1 u) y else 0

lemma cost_upper (hs : Sym b) (R T : Rules C) {s : List (Option ι)} (e : road a = s) :
    (wordCost (act b (letter R)) a : ℝ) - wordCost (act b (letter T)) a ≤
      ∑ z ∈ foot b 1 s, penalty b R T s a z := by
  subst s
  obtain ⟨v,hv,h⟩ := shortest (act b (letter T)) a
  change v.length = wordCost (act b (letter T)) a at hv
  obtain ⟨fin,eq,bitsEq⟩ := (same_iff ..).mp h
  let S := (foot b 1 (road a)).filter fun z => Bad R T (localWord b z 1 a)
  have incl (z) (hz : z ∉ S) :
      val (letter R) (localWord b z 1 v) = val (letter R) (localWord b z 1 a) := by
    by_cases inF : z ∈ foot b 1 (road a)
    · exact by_contra fun ne => hz (mem_filter.mpr ⟨inF,_,
        local_optimal hs hv h z,(eq z).symm,Ne.symm ne⟩)
    have l := local_optimal hs hv h z
    rw [(absent b z 1 a inF).1,List.length_nil] at l
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero l),(absent b z 1 a inF).1]
  rw [sub_le_iff_le_add',← hv]
  have sub : ∑ z ∈ S, penalty b R T (road a) a z =
      ∑ z ∈ foot b 1 (road a), penalty b R T (road a) a z := by
    refine sum_subset (filter_subset ..) ?_
    intro z hz hn
    exact ite_eq_right (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
  rw [← sub]
  refine rebuild hs S _ fin bitsEq incl ?_
  intro z hz
  obtain ⟨inF,bad⟩ := mem_filter.mp hz
  obtain ⟨_,_,_,p⟩ := chain b inF
  obtain ⟨x,path,anchor⟩ := p.best (fun y => markBit b y 1 a)
  refine ⟨localWord b z 1 a,_,x,path,anchor.imp_right Or.inl,rfl,?_⟩
  rw [local_length,penalty,ite_eq_left bad]
  exact le_add_of_nonneg_left (by positivity)

lemma cost_lower [DecidableEq C] (hs : Sym b) (incl : R ⊆ T) {n : ℕ} (hn : 0 < n)
    (r : ∀ w : List C, w.length = n → w ∉ R)
    (t : ∀ w : List C, w.length = n → w ∈ T)
    {s : List (Option ι)} (e : road a = s) :
    (∑ z ∈ foot b 1 s, if localWord b z 1 a ∈ specials C n then (1:ℝ) else 0) ≤
      (wordCost (act b (letter R)) a : ℝ) - wordCost (act b (letter T)) a := by
  subst s
  obtain ⟨v,hv,h⟩ := shortest (act b (letter R)) a
  obtain ⟨fin,eq,bitsEq⟩ := (same_iff ..).mp h
  let S := (foot b 1 (road a)).filter fun z => localWord b z 1 a ∈ specials C n
  have off (z : H) (_ : z ∉ S) :
      val (letter T) (localWord b z 1 v) = val (letter T) (localWord b z 1 a) := by
    rw [← letter_map incl,← letter_map incl,eq]
  rw [← sum_filter]
  have e : (∑ _z ∈ S, (1:ℝ)) = -∑ _z ∈ S, (-1:ℝ) := by simp
  rw [e,le_sub_comm,sub_neg_eq_add,show wordCost (act b (letter R)) a = v.length from hv.symm]
  refine rebuild hs S _ fin bitsEq off ?_
  intro z hz
  obtain ⟨w,l,hw⟩ := specials_mem (mem_filter.mp hz).2
  have pos : 0 < w.length := l.symm ▸ hn
  have le := coupon_minimal pos (r w l) ((eq z).trans (congrArg (val (letter R)) hw))
  rw [coupon_length] at le
  have non : localWord b z 1 v ≠ [] := by intro nil; rw [nil,List.length_nil] at le; omega
  refine ⟨visit w,0,z,.nil,.inr (.inr ⟨rfl,non⟩),?_,?_⟩
  · rw [hw,cheaper pos (t w l)]
  rw [visit_length]
  push_cast
  linarith [show (2:ℝ)*w.length + 3 ≤ (localWord b z 1 v).length by exact_mod_cast le]

end Cheeger.Speed.Route
