module

public import Proofs.Definitions
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace ChainLengths

variable {a : ℕ → ℕ} {m n r i j k : ℕ}

theorem Chain.take (h : Chain a r) (hi : i ≤ r) : Chain a i :=
  ⟨h.1, fun l hl => h.2 l (lt_of_lt_of_le hl hi)⟩

theorem Chain.positive (h : Chain a r) (hi : i ≤ r) : 0 < a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [h.1]
    | succ i =>
      obtain ⟨j, hj, k, hk, e⟩ := h.2 i hi
      rw [e]
      exact Nat.add_pos_left (ih j (by omega) (by omega)) _

theorem Chain.append (h : Chain a r) (hj : j ≤ r) (hk : k ≤ r) :
    ∃ b, Chain b (r + 1) ∧ (∀ l ≤ r, b l = a l) ∧ b (r + 1) = a j + a k := by
  let b := fun l => if l ≤ r then a l else a j + a k
  have eq : ∀ l ≤ r, b l = a l := fun l hl => by simp [b, hl]
  have last : b (r+1) = a j + a k := by simp [b]
  refine ⟨b, ⟨(eq 0 (Nat.zero_le _)).trans h.1, ?_⟩, eq, last⟩
  intro l hl
  by_cases e : l = r
  · subst l
    exact ⟨j, hj, k, hk, by rw [last, eq j hj, eq k hk]⟩
  obtain ⟨u, hu, v, hv, hvu⟩ := h.2 l (by omega)
  exact ⟨u, hu, v, hv, by rw [eq _ (by omega), hvu, eq u (by omega), eq v (by omega)]⟩

theorem exists_chain (hn : 0 < n) : ∃ r, Reaches n r := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, fun _ => 1, ⟨rfl, by simp⟩, rfl⟩
  | succ n _ ih =>
    obtain ⟨r, a, h, ha⟩ := ih
    obtain ⟨b, hb, _, e⟩ := h.append (le_refl r) (Nat.zero_le r)
    exact ⟨r+1, b, hb, by rw [e, ha, h.1]⟩

theorem minimal (hn : 0 < n) : Reaches n (length n) := by
  classical
  unfold length
  rw [dite_eq_left (exists_chain hn)]
  exact Nat.find_spec _

theorem Reaches.le (h : Reaches n r) : length n ≤ r := by
  classical
  have ex : ∃ j, Reaches n j := ⟨r, h⟩
  unfold length
  rw [dite_eq_left ex]
  exact Nat.find_min' ex h

theorem Reaches.pos (h : Reaches n r) : 0 < n := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ha.positive le_rfl

theorem Chain.doubles (h : Chain a r) (k : ℕ) :
    ∃ b, Chain b (r + k) ∧ (∀ i ≤ r, b i = a i) ∧ b (r + k) = 2 ^ k * a r := by
  induction k with
  | zero => exact ⟨a, h, fun _ _ => rfl, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb, he, hend⟩ := ih
    obtain ⟨c, hc, hcb, hlast⟩ := hb.append (le_refl _) (le_refl _)
    refine ⟨c, hc, fun i hi => (hcb i (by omega)).trans (he i hi), ?_⟩
    rw [← Nat.add_assoc, hlast, hend, pow_succ]
    ring

theorem Reaches.doubles (h : Reaches n r) (k : ℕ) :
    Reaches (2^k * n) (r+k) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, _, hlast⟩ := ha.doubles k
  exact ⟨b, hb, hlast⟩

theorem Chain.sort (h : Chain a r) :
    ∃ b l, l ≤ r ∧ Chain b l ∧ (∀ i < l, b i < b (i+1)) ∧ b l = a r := by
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
      obtain ⟨p,hp,q,hq,hsum⟩ := h.2 j hj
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
      exact ⟨u,hu,v,hv,by rw [eu,ev,← hsum,he]⟩
  · obtain ⟨j,hj,hj'⟩ := enum _ hn
    rcases lt_or_eq_of_le hj with lt|eq
    · have := asc le_rfl lt
      have := ((mem _).mp (bm l le_rfl)).2
      omega
    · rwa [eq] at hj'

theorem shortest_increasing (hn : 0 < n) :
    ∃ a, Chain a (length n) ∧ (∀ i < length n, a i < a (i+1)) ∧ a (length n) = n := by
  obtain ⟨a,ha,he⟩ := minimal hn
  obtain ⟨b,l,hl,hb,hs,hbe⟩ := ha.sort
  have hr : Reaches n l := ⟨b,hb,hbe.trans he⟩
  rw [le_antisymm hr.le hl]
  exact ⟨b,hb,hs,hbe.trans he⟩

end ChainLengths
