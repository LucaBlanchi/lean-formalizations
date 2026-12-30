module

public import Proofs.Effective.Cache

/-! Split a signed program at the last exception. Within the final run
one split per requested intermediate register suffices. -/
@[expose] public noncomputable section
namespace AMC.Effective
open Finset Simulation

structure State (a : ℕ → ℤ) (t m : ℕ) (S : Set ℤ) : Prop where
  cache : Cache S t m
  own : Own S (peak a t:ℤ)
  bound : ∀ z ∈ S, Int.natAbs z ≤ peak a t

variable {a : ℕ → ℤ} {s t m f : ℕ} {S : Set ℤ}

lemma State.step (h : State a t m S) (x : Formula S (a (t+1)) 2 2) :
    State a (t+1) (m+1) (insert (a (t+1)) S) := by
  have own : Own (insert (a (t+1)) S) (a (t+1)) := .var (.inl rfl)
  have e : peak a (t+1) = max (peak a t) (a (t+1)).natAbs := rfl
  refine ⟨h.cache.add x,?_,?_⟩
  · rw [e]
    rcases le_total (peak a t) (a (t+1)).natAbs with l|l
    · rw [max_eq_right l];exact own.abs
    rw [max_eq_left l];exact h.own.keep _
  intro z hz
  rw [e]
  rcases hz with rfl|inS
  · exact le_max_right _ _
  exact (h.bound z inS).trans (le_max_left _ _)

lemma State.run (h : State a s m S) (l : s ≤ t)
    (sq : ∀ j,s≤j → j<t → mag a (j+1) = peak a j ^2) :
    State a t (m+1) (insert (peak a t:ℤ) S) := by
  have e := (finish_run l sq).1
  have p := h.cache.run (high_two _ _) h.own h.bound (t-s)
  rw [Nat.add_sub_of_le l,← e] at p
  refine ⟨p,.var (.inl rfl),?_⟩
  intro z hz
  rcases hz with rfl|inS
  · simp
  rw [e]
  exact (h.bound z inS).trans (Nat.le_self_pow (by positivity) _)

lemma State.split (h : State a s m S) (l : s ≤ t)
    (sq : ∀ j,s≤j → j<t → mag a (j+1) = peak a j ^2)
    (L : Finset ℕ) (mem : ∀ j ∈ L, s < j ∧ j ≤ t) :
    ∃ n T, n ≤ m+L.card+1 ∧ State a t n T ∧
      (∀ z, Own S z → Own T z) ∧ ∀ j ∈ L, Own T (a j) := by
  induction L using Finset.strongInductionOn generalizing t with
  | _ L ih =>
    by_cases ne : L.Nonempty
    · let j := L.max' ne
      have jL : j ∈ L := L.max'_mem ne
      obtain ⟨sj,jt⟩ := mem j jL
      have partialRun := fun i hi (e : i < j) => sq i hi (e.trans_le jt)
      obtain ⟨n,T,b,h',old,ok⟩ := ih (L.erase j) (erase_ssubset jL)
        sj.le partialRun (fun i hi => ⟨(mem i (mem_of_mem_erase hi)).1,L.le_max' _ (mem_of_mem_erase hi)⟩)
      have late : Own T (a j) := by
        have eq := (finish_run sj.le partialRun).2 sj
        have u := h'.own
        rw [← eq,mag,Int.natCast_natAbs] at u
        rcases le_total 0 (a j) with z|z
        · rwa [abs_of_nonneg z] at u
        rw [abs_of_nonpos z] at u
        simpa using u.neg
      refine ⟨n+1,_,by rw [card_erase_of_mem jL] at b;have := card_pos.mpr ne;omega,
        h'.run jt (fun i hi => sq i (by omega)),fun z hz => (old z hz).keep _,?_⟩
      intro i hi
      by_cases e : i = j
      · subst i;exact late.keep _
      exact (ok i (mem_erase.mpr ⟨e,hi⟩)).keep _
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨m+1,_,by simp,h.run l sq,fun _ hz => hz.keep _,by simp⟩

lemma registers (ha : Program a t) (hf : errors a t ≤ f)
    (L : Finset ℕ) (mem : ∀ j ∈ L, j ≤ t) :
    ∃ m S, m ≤ 4*f+L.card ∧ State a t m S ∧ ∀ j ∈ L, Own S (a j) := by
  induction f generalizing L t with
  | _ =>
    by_cases ht : t = 0
    · subst t
      have e : peak a 0 = 2 := by simp [peak,high,mag,ha.1]
      refine ⟨0,{1,2},Nat.zero_le _,⟨initial,?_,?_⟩,?_⟩
      · rw [e];exact .var (by simp)
      · intro z hz;rw [e];simp at hz;rcases hz with rfl|rfl <;> decide
      intro j hj
      rw [Nat.eq_zero_of_le_zero (mem j hj),ha.1]
      exact .var (.inl rfl)
    first
    | exact (ht (ha.empty hf)).elim
    | rename_i f ih
      obtain ⟨k,hk,lim,sq⟩ := cut hf
      have kp : 0 < k := by
        by_contra! h
        have b := sq 0 (by omega) (by omega)
        obtain ⟨j,hj,l,hl,e⟩ := ha.2 0 (by omega)
        simp only [Nat.eq_zero_of_le_zero hj,Nat.eq_zero_of_le_zero hl,ha.1] at e
        rcases e with e|e|e <;> norm_num [mag,peak,high,e,ha.1] at b
      obtain ⟨i,hi,j,hj,gate⟩ := ha.operands hk
      let F := L.filter (fun v => v ≤ k)
      let G := L.filter (fun v => ¬ v ≤ k)
      have count : F.card+G.card = L.card := card_filter_add_card_filter_not _
      let A := insert i (insert j F)
      have len : A.card ≤ F.card+2 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
      let R := A.erase k
      have l : R.card ≤ F.card+2 := (card_le_card (erase_subset _ _)).trans len
      have sub (v : ℕ) (hv : v ∈ R) : v ≤ k-1 := by
        obtain ⟨ne,inA⟩ := mem_erase.mp hv
        rcases mem_insert.mp inA with rfl|a
        · exact hi
        rcases mem_insert.mp a with rfl|b
        · exact hj
        have := (mem_filter.mp b).2;omega
      obtain ⟨m,S,b,h,old⟩ := ih (ha.take (by omega)) lim R sub
      have oi := old i (mem_erase.mpr ⟨by omega,mem_insert_self _ _⟩)
      have oj := old j (mem_erase.mpr ⟨by omega,mem_insert_of_mem (mem_insert_self _ _)⟩)
      have x : Formula S (a k) 2 2 := by
        rcases gate with e|e|e
        · rw [e];exact (oi.add oj).weaken (by decide) le_rfl
        · rw [e];exact (oi.mul oj).weaken le_rfl (by decide)
        rw [e];exact (oi.sub oj).weaken (by decide) le_rfl
      have q : State a k (m+1) (insert (a k) S) := by
        have z := h.step (by rwa [Nat.sub_add_cancel kp])
        rwa [Nat.sub_add_cancel kp] at z
      obtain ⟨n,T,c,z,keep,out⟩ := q.split hk sq G (by
        intro v hv;obtain ⟨e,u⟩ := mem_filter.mp hv;exact ⟨by omega,mem v e⟩)
      refine ⟨n,T,by omega,z,fun v hv => ?_⟩
      by_cases e : v ≤ k
      · apply keep
        rcases lt_or_eq_of_le e with w|rfl
        · exact (old v (mem_erase.mpr ⟨w.ne,mem_insert_of_mem
            (mem_insert_of_mem (mem_filter.mpr ⟨hv,e⟩))⟩)).keep _
        exact .var (.inl rfl)
      exact out v (mem_filter.mpr ⟨hv,e⟩)

end AMC.Effective
