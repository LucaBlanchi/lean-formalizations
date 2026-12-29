module

public import Proofs.AssemblyIndices
public import Proofs.Isolate

@[expose] public section
namespace EhrhartCaps
open Set
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {i j : ι} {a D : ℕ} {f g : ℕ → ℚ}
  {m : ℕ → ℕ} {R S T : ℕ → Prop}

/-- Unplaced cuts. R lists the degrees for which the desired index is already forced. -/
def Bundle (i : ι) (D : ℕ) (m : ℕ → ℕ) (f : ℕ → ℚ) (R : ℕ → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (C : J → Cut ι),
    (∀ t, (C t).Regular D ∧ Deep (C t) (Pi.single i 1) ∧ Limits m (C t)) ∧
    Supplies R m C ∧ IsPolynomial ((∑ t, L (C t).cap) - f)

def unitTerm (j a n : ℕ) := -((n:ℚ)^j * Int.fract ((n:ℚ)/a))

namespace Bundle

omit [Fintype ι] in
theorem zero (h : ∀ k, R k → m k = 1) : Bundle i D m 0 R := by
  refine ⟨Empty,inferInstance,(fun t => nomatch t),(fun j => nomatch j),
    fun k hk e => (e (h k hk)).elim,?_⟩
  simpa using IsPolynomial.zero

omit [Fintype ι] in
theorem add (h : Bundle i D m f R) (k : Bundle i D m g S) (e : ∀ t, T t → R t ∨ S t) :
    Bundle i D m (f+g) T := by
  obtain ⟨A,_,F,hF,hA,h⟩ := h
  obtain ⟨B,_,G,hG,hB,k⟩ := k
  refine ⟨A ⊕ B,inferInstance,Sum.elim F G,fun x => by cases x with
    | inl x => exact hF x
    | inr x => exact hG x,?_,?_⟩
  · intro j hj ne
    rcases e j hj with h|h
    · obtain ⟨x,hx⟩ := hA j h ne
      exact ⟨.inl x,hx⟩
    · obtain ⟨x,hx⟩ := hB j h ne
      exact ⟨.inr x,hx⟩
  · rw [Fintype.sum_sum_type,add_sub_add_comm]
    exact h.add k

omit [Fintype ι] in
theorem sum {F : ℕ → ℕ → ℚ} (d : ℕ) (h : ∀ t < d, Bundle i D m (F t) (· = t)) :
    Bundle i D m (∑ t ∈ Finset.range d, F t) (· < d) := by
  induction d with
  | zero => rw [Finset.sum_range_zero];exact zero (by simp)
  | succ d ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun t ht => h _ (by omega))).add (h d (by omega)) (by intro;omega)

theorem isolate (hd : 2 ≤ Fintype.card ι) (ha : 0 < a) (hq : a+1 ∣ D)
    {k : ℕ} (h : Isolate a (Fintype.card ι) k f)
    (hb : ∀ t ≤ k, a+1 ∣ m t) (he : ∀ t, R t → t = k ∧ m t = a+1) :
    Bundle i D m f R := by
  obtain ⟨l,hc,⟨c,hm,hm'⟩,hp⟩ := h
  choose C hC hL hD ht using fun t => normal_cap i hd ha hq (l.get t) (hc _ (l.get_mem t)).1
  refine ⟨Fin l.length,inferInstance,C,fun t => ⟨hC t,hD t,_,_,ht t,
    fun j hj => hb j (hj.trans (hc _ (l.get_mem t)).2)⟩,?_,?_⟩
  · intro t h _
    obtain ⟨rfl,e⟩ := he _ h
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨u,by rw [e,←hm'];exact ht u⟩
  · have e : ∑ t : Fin l.length, (l.get t).count a = total a l := by
      funext n
      rw [Finset.sum_apply,total,←List.sum_ofFn]
      conv_rhs => rw [←List.ofFn_get l,List.map_ofFn]
      rfl
    simp_rw [hL,e]
    exact hp

theorem term (hd : 2 ≤ Fintype.card ι) (ha : 0 < a) {k : ℕ} (hk : k < Fintype.card ι)
    (hm : 0 < m k) (hdv : m k ∣ D) (hm' : ∀ t ≤ k, m k ∣ m t)
    (hq : a ∣ m k) (ht : k+1 = Fintype.card ι → a = m k) :
    Bundle i D m (unitTerm k a) (· = k) := by
  have hh : Bundle i D m (unitTerm k a) (fun t => t=k ∧ m k = a) := by
    obtain _|a := a
    · omega
    by_cases h : a=0
    · subst a
      have e : unitTerm k 1 = 0 := by ext; simp [unitTerm]
      rw [e];exact zero (by rintro t ⟨rfl,h⟩;exact h)
    unfold unitTerm
    exact isolate hd (Nat.pos_of_ne_zero h) (hq.trans hdv) (by simpa using isolate_period (Nat.pos_of_ne_zero h) hk)
      (fun t h => hq.trans (hm' t h)) (by rintro t ⟨rfl,h⟩; exact ⟨rfl,h⟩)
  by_cases e : a = m k
  · simpa [e] using hh
  have h : 0 < m k - 1 := by
    have := Nat.le_of_dvd hm hq
    omega
  have he : m k - 1 + 1 = m k := by omega
  have hd' : k + 2 ≤ Fintype.card ι := by
    have := mt ht e
    omega
  have hz : Bundle i D m 0 (· = k) := isolate hd h (by rwa [he]) (isolate_null h hd')
    (by simpa only [he]) (by rintro t rfl;exact ⟨rfl,he.symm⟩)
  simpa using hh.add hz (T:=(· = k)) (fun _ h => .inr h)

theorem realize (hij : i ≠ j) (hm : m (Fintype.card ι) = 1)
    (h : Bundle i D m f (· < Fintype.card ι)) (symm : Bool) :
    ∃ P : Set (ι → ℝ), Polytope P D ∧ 0 ∈ interior P ∧ Indices m P ∧
      (symm = true → ∀ x ∈ P, -x ∈ P) ∧ IsPolynomial (L P - if symm then f+f else f) := by
  obtain ⟨A,_,G,hG,hS,hp⟩ := h
  let e := (Fintype.equivFin A).symm
  obtain ⟨C,hr,hc,ht,hf,hd,he⟩ := arrange hij (G ∘ e)
    (fun s => (hG _).1) (fun s => (hG _).2.1)
  have h' : IsPolynomial ((∑ t, L (C t).cap) - f) := by
    simp_rw [hc,Function.comp_apply]
    rwa [Equiv.sum_comp e (fun t => L (G t).cap)]
  have hL : ∀ t, Limits m (C t) := by
    intro t
    obtain ⟨j,q,hj,hq⟩ := (hG (e t)).2.2
    exact ⟨j,q,ht t _ _ hj,hq⟩
  have hsup : Supplies (· < Fintype.card ι) m C := by
    intro k hk ne
    obtain ⟨u,hu⟩ := hS k hk ne
    obtain ⟨t,rfl⟩ := e.surjective u
    exact ⟨t,ht t _ _ hu⟩
  cases symm with
  | false =>
    obtain ⟨ht,hk⟩ := assembly C _ aux_poly hr hf hd
    exact ⟨_,ht,aux_interior (subset_union_left.trans (subset_convexHull ℝ _)),
      assembly_indices C hr hf hd hm hL hsup,by simp,by simpa using hk.add h'⟩
  | true =>
    obtain ⟨ht,hk⟩ := twin C hr hf hd he
    refine ⟨_,ht,aux_interior (subset_union_left.trans (subset_convexHull ℝ _)),
      ?_,fun _ => pair_symm C,?_⟩
    · refine assembly_indices (D:=D) (pair C) ?_ ?_ (pair_separation C hd he) hm ?_ ?_
      · rintro (t|t)
        · exact hr t
        · exact (hr t).place unimod_neg Grid.zero
      · rintro (t|t) x hx
        · exact hf t hx
        · exact ((C t).flip_far _).mpr (hf t (aux_neg hx))
      · rintro (t|t)
        · exact hL t
        obtain ⟨j,q,hj,hq⟩ := hL t
        exact ⟨j,q,hj.place unimod_neg Grid.zero,hq⟩
      · intro k hk ne
        obtain ⟨u,hu⟩ := hsup k hk ne
        exact ⟨.inl u,hu⟩
    · convert hk.add (h'.add h') using 1
      simp only [ite_true]
      abel
end Bundle
end EhrhartCaps
