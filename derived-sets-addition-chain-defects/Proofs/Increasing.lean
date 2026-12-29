module

public import Proofs.Closure
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-! Identification with the increasing-chain model in Section 2. -/
@[expose] public section
namespace AdditionDefects

variable {s : Bool} {a : ℕ → ℕ} {r n : ℕ}

theorem Chain.sort (h : Chain false a r) :
    ∃ b l, l ≤ r ∧ Chain false b l ∧ (∀ i < l, b i < b (i+1)) ∧ b l = a r := by
  let S := ((Finset.range (r+1)).image a).filter (· ≤ a r)
  have mem (x : ℕ) : x ∈ S ↔ (∃ i ≤ r, a i = x) ∧ x ≤ a r := by
    simp [S,Finset.mem_image]
  have pos (x : ℕ) (hx : x ∈ S) : 0 < x := by
    obtain ⟨i,hi,rfl⟩ := ((mem x).mp hx).1
    exact h.positive hi
  have hn := (mem (a r)).mpr ⟨⟨r,le_rfl,rfl⟩,le_rfl⟩
  have hc : S.card ≤ r+1 :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_range _).le)
  let l := S.card - 1
  have e : S.card = l+1 := by
    have := Finset.card_pos.mpr (show S.Nonempty from ⟨_,hn⟩)
    unfold l
    omega
  let b (i : ℕ) := if hi : i < l+1 then S.orderEmbOfFin e ⟨i,hi⟩ else 0
  have bm (i : ℕ) (hi : i ≤ l) : b i ∈ S := by
    unfold b
    rw [dite_eq_left (Nat.lt_succ_of_le hi)]
    exact S.orderEmbOfFin_mem e _
  have enum (x : ℕ) (hx : x ∈ S) : ∃ j ≤ l, b j = x := by
    have he : x ∈ Set.range (S.orderEmbOfFin e) := by rw [S.range_orderEmbOfFin e]; exact hx
    obtain ⟨⟨j,hj⟩,hjx⟩ := he
    exact ⟨j,by omega,by unfold b; rw [dite_eq_left hj]; exact hjx⟩
  have asc {i j : ℕ} (hj : j ≤ l) (hij : i < j) : b i < b j := by
    unfold b
    rw [dite_eq_left (by omega : i < l+1),dite_eq_left (by omega : j < l+1)]
    exact (S.orderEmbOfFin e).strictMono (Fin.mk_lt_mk.mpr hij)
  have start : b 0 = 1 := by
    obtain ⟨j,hj,h1⟩ := enum 1 ((mem 1).mpr ⟨⟨0,Nat.zero_le _,h.1⟩,h.positive le_rfl⟩)
    by_cases h0 : j = 0
    · rwa [h0] at h1
    have := asc hj (by omega : 0 < j)
    have hp := pos _ (bm 0 (Nat.zero_le _))
    omega
  refine ⟨b,l,by omega,⟨start,?_⟩,fun i hi => asc hi (Nat.lt_succ_self _),?_⟩
  · intro i hi
    obtain ⟨⟨j,hj,he⟩,hle⟩ := (mem _).mp (bm (i+1) hi)
    cases j with
    | zero =>
      have := asc hi (by omega : 0 < i+1)
      rw [h.1] at he
      exact ((show b 0 < b (i+1) from this).ne (start.trans he)).elim
    | succ j =>
      obtain ⟨p,hp,q,hq,_,hsum⟩ := h.2 j hj
      have aux (t : ℕ) (ht : t ≤ j) (hlt : a t < b (i+1)) :
          ∃ k ≤ i, b k = a t := by
        obtain ⟨k,hk,hkt⟩ := enum _ ((mem _).mpr ⟨⟨t,by omega,rfl⟩,hlt.le.trans hle⟩)
        refine ⟨k,?_,hkt⟩
        by_contra! hnt
        rcases lt_or_eq_of_le (show i + 1 ≤ k from hnt) with lt|eq
        · have := asc hk lt
          omega
        · rw [← eq] at hkt
          omega
      have pp := h.positive (by omega : p ≤ r)
      have pq := h.positive (by omega : q ≤ r)
      obtain ⟨u,hu,eu⟩ := aux p hp (by omega)
      obtain ⟨v,hv,ev⟩ := aux q hq (by omega)
      exact ⟨u,hu,v,hv,by simp,by rw [eu,ev,← hsum,he]⟩
  · obtain ⟨j,hj,hj'⟩ := enum _ hn
    rcases lt_or_eq_of_le hj with lt|eq
    · have := asc le_rfl lt
      have := ((mem _).mp (bm l le_rfl)).2
      omega
    · rwa [eq] at hj'

theorem shortest_increasing (s : Bool) (hn : 0 < n) :
    ∃ a, Chain s a (length s n) ∧ (∀ i < length s n, a i < a (i+1)) ∧ a (length s n) = n := by
  obtain ⟨a,ha,he⟩ := minimal s hn
  cases s with
  | false =>
    obtain ⟨b,l,hl,hb,hs,hbe⟩ := ha.sort
    have hr : Reaches false n l := ⟨b,hb,hbe.trans he⟩
    rw [le_antisymm hr.le hl]
    exact ⟨b,hb,hs,hbe.trans he⟩
  | true =>
    refine ⟨a,ha,?_,he⟩
    intro i hi
    obtain ⟨j,_,k,hk,hj,e⟩ := ha.2 i hi
    rw [e,hj rfl]
    exact Nat.lt_add_of_pos_right (ha.positive (by omega))

theorem increasing_eq_padded (s : Bool) : increasingDefects s = padded s := by
  ext x
  constructor
  · rintro ⟨a,r,ha,_,rfl⟩
    exact padded_iff.mpr ⟨_,r,⟨a,ha,rfl⟩,rfl⟩
  rintro ⟨n,hn,k,rfl⟩
  induction k with
  | zero =>
    obtain ⟨a,ha,hs,he⟩ := shortest_increasing s hn
    exact ⟨a,_,ha,hs,by simp [he,defect]⟩
  | succ k ih =>
    obtain ⟨a,r,ha,hinc,he⟩ := ih
    obtain ⟨b,hb,hba,h2⟩ := ha.append (le_refl _) (le_refl _) (fun _ => rfl)
    obtain ⟨c,hc,hcb,h3⟩ := hb.append (le_refl _) (Nat.le_succ r) (fun _ => rfl)
    obtain ⟨d,hd,hdc,h4⟩ := hc.append (le_refl _) (show r ≤ r+2 by omega) (fun _ => rfl)
    have hp := ha.positive le_rfl
    have hd' : d (r+3) = 2^2*a r := by
      rw [show r+3 = r+1+1+1 by rfl,h4,h3,h2,hcb r (by omega),hba r le_rfl]
      omega
    refine ⟨d,r+3,hd,?_,?_⟩
    · intro i hi
      by_cases last : i = r+2
      · subst i; rw [hd',hdc _ le_rfl,h3,h2,hba _ le_rfl]; omega
      rw [hdc _ (by omega),hdc _ (by omega)]
      by_cases next : i = r+1
      · subst i; rw [h3,hcb _ le_rfl,h2,hba _ le_rfl]; omega
      rw [hcb _ (by omega),hcb _ (by omega)]
      by_cases base : i = r
      · subst i; rw [h2,hba _ le_rfl]; omega
      rw [hba _ (by omega),hba _ (by omega)]
      exact hinc i (by omega)
    rw [hd',log_doubles hp]
    push_cast
    linarith

end AdditionDefects
