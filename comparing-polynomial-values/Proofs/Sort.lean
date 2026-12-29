module

public import Proofs.Joint

/-! Any joint chain can be rearranged to end at its largest requested
value, using no more slots. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Finset

variable {b : ℕ → ℕ} {r : ℕ}

lemma sorted {M : ℕ} (h : Chain b r) (out : Holds b r M) :
    ∃ c, Chain c r ∧ c r = M ∧ ∀ x ≤ M, Holds b r x → Holds c r x := by
  let S := ((range (r+1)).image b).filter (· ≤ M)
  have mem (x : ℕ) : x ∈ S ↔ Holds b r x ∧ x ≤ M := by
    simp [S,Holds]
  have ok : M ∈ S := (mem _).mpr ⟨out,le_rfl⟩
  have pos (x : ℕ) (hx : x ∈ S) : 0 < x := by
    obtain ⟨j,hj,rfl⟩ := ((mem x).mp hx).1
    exact h.pos hj
  have one : 1 ∈ S := (mem _).mpr ⟨⟨0,by omega,h.1⟩,pos M ok⟩
  have step (x : ℕ) (hx : x ∈ S) (hx' : 1 < x) : ∃ y ∈ S, ∃ z ∈ S,
      y < x ∧ z < x ∧ (x = y+z ∨ x = y*z) := by
    obtain ⟨ex,le⟩ := (mem x).mp hx
    unfold Holds at ex
    let j := Nat.find ex
    have hu : j ≤ r ∧ b j = x := Nat.find_spec ex
    have ne (i : ℕ) (hi : i < j) : b i ≠ x := fun e => Nat.find_min ex hi ⟨by omega,e⟩
    cases ej : j with
    | zero =>
      have : x = 1 := by rw [← hu.2,ej,h.1]
      omega
    | succ k =>
      obtain ⟨l,hl,m,hm,e⟩ := h.2 k (by omega)
      rw [← ej,hu.2] at e
      obtain ⟨ll,lm⟩ := op_le (h.pos (by omega : l ≤ r)) (h.pos (by omega : m ≤ r)) e
      exact ⟨b l,(mem _).mpr ⟨⟨l,by omega,rfl⟩,ll.trans le⟩,
        b m,(mem _).mpr ⟨⟨m,by omega,rfl⟩,lm.trans le⟩,
        ll.lt_of_ne (ne l (by omega)),lm.lt_of_ne (ne m (by omega)),e⟩
  obtain ⟨k,card⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr (show S.Nonempty from ⟨M,ok⟩)).ne'
  have sk : k ≤ r := by
    have le : S.card ≤ r+1 :=
      (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
    omega
  let u := S.orderEmbOfFin card
  let c (i : ℕ) := if hi : i ≤ k then u ⟨i,by omega⟩ else M
  have eq (i : Fin (k+1)) : c i = u i := by
    unfold c
    rw [dite_eq_left (by omega)]
  have enum (x : ℕ) (hx : x ∈ S) : ∃ i : Fin (k+1), u i = x := by
    change x ∈ Set.range u
    rw [show Set.range u = (S:Set ℕ) from range_orderEmbOfFin _ _]
    exact hx
  have all (i : Fin (k+1)) : u i ∈ S := orderEmbOfFin_mem _ _ _
  have last : c k = M := by
    let l : Fin (k+1) := ⟨k,by omega⟩
    obtain ⟨j,ej⟩ := enum _ ok
    have := u.monotone (show j ≤ l by exact Fin.mk_le_mk.mpr (by omega))
    change c l = M
    rw [eq]
    exact le_antisymm ((mem _).mp (all l)).2 (ej ▸ this)
  have first : c 0 = 1 := by
    let l : Fin (k+1) := ⟨0,by omega⟩
    obtain ⟨j,ej⟩ := enum _ one
    have le := u.monotone (show l ≤ j from Nat.zero_le _)
    change c l = 1
    rw [eq]
    exact le_antisymm (le.trans ej.le) (pos _ (all _))
  have top (i : ℕ) (hi : k ≤ i) : c i = M := by
    rcases hi.eq_or_lt with rfl|lt
    · exact last
    exact dite_eq_right lt.not_ge
  refine ⟨c,⟨first,?_⟩,top _ sk,?_⟩
  · intro j hj
    by_cases large : k ≤ j
    · exact ⟨j,le_rfl,0,by omega,.inr (by rw [top _ (by omega),top _ large,first,mul_one])⟩
    let i : Fin (k+1) := ⟨j+1,by omega⟩
    have gt : 1 < u i := by
      have ini := (eq (0:Fin (k+1))).symm.trans first
      rw [← ini]
      exact u.strictMono (show (0:Fin (k+1)) < i from Nat.succ_pos j)
    obtain ⟨y,hy,z,hz,ly,lz,op⟩ := step _ (all i) gt
    obtain ⟨p,rfl⟩ := enum _ hy
    obtain ⟨q,rfl⟩ := enum _ hz
    have lp : p.val < j+1 := u.lt_iff_lt.mp ly
    have lq : q.val < j+1 := u.lt_iff_lt.mp lz
    refine ⟨p,by omega,q,by omega,?_⟩
    have eo : c (j+1) = u i := eq i
    rwa [eo,eq,eq]
  intro x hx ex
  obtain ⟨i,hi⟩ := enum _ ((mem _).mpr ⟨ex,hx⟩)
  exact ⟨i,by omega,(eq i).trans hi⟩

end PolyPowers
