module

public import Proofs.Odd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Endpoint families. Each stage keeps a dictionary of odd words with
pairwise distinct suffixes. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {a b c d X Y Z V R Q H I x y g h i j s r N : ℕ}
  {P P' : ℕ → Prop} {D E : Finset ℕ}

def Many (a c : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ S : Finset ℕ, a ≤ S.card*c ∧ ∀ x ∈ S, P x

theorem Many.weaken (h : Many a c P) (hh : b*c ≤ a*d) (hc : 0 < c)
    (hp : ∀ x, P x → P' x) : Many b d P' := by
  obtain ⟨S,hs,hh'⟩ := h
  refine ⟨S,?_,fun x hx => hp x (hh' x hx)⟩
  apply Nat.le_of_mul_le_mul_right _ hc
  exact hh.trans ((Nat.mul_le_mul_right d hs).trans (by rw [mul_right_comm]))

theorem Many.one (h : P x) : Many 1 1 P := ⟨{x},by simp,by simpa⟩

theorem Many.branch {next : ℕ → ℕ → Prop} (hp : Many a c P)
    (hn : ∀ x, P x → Many b d (next x))
    (inj : ∀ x y z, P x → P y → next x z → next y z → x = y)
    (endp : ∀ x z, P x → next x z → P' z) : Many (a*b) (c*d) P' := by
  obtain ⟨S,hs,h⟩ := hp
  have aux (x) (hx : x ∈ S) : ∃ T : Finset ℕ, b ≤ T.card*d ∧ ∀ y ∈ T, next x y :=
    hn _ (h x hx)
  choose! T ht using aux
  have dis : (↑S : Set ℕ).PairwiseDisjoint T := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun z hz hz' => ne (inj x y z (h x hx) (h y hy)
      ((ht x hx).2 z hz) ((ht y hy).2 z hz'))
  refine ⟨S.biUnion T,?_,?_⟩
  · have hh := sum_le_sum (s:=S) (fun x hx => (ht x hx).1)
    rw [sum_const,smul_eq_mul,← sum_mul] at hh
    rw [card_biUnion dis]
    refine (Nat.mul_le_mul_right b hs).trans ?_
    rw [mul_right_comm,mul_comm c d,← mul_assoc]
    exact Nat.mul_le_mul_right _ hh
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  exact endp _ _ (h x hx) ((ht x hx).2 z hz)

structure Shelf (D : Finset ℕ) (R X : ℕ) : Prop where
  odd : ∀ H ∈ D, Odd H
  le : ∀ H ∈ D, H ≤ X
  inj : ∀ H ∈ D, ∀ I ∈ D, H ≡ I [MOD 2^R] → H = I

theorem Shelf.insert (h : Shelf D R X) (he : X ≤ Y) (hy : Odd Y)
    (hn : Y % 2^R ∉ D.image (· % 2^R)) : Shelf (insert Y D) R Y := by
  have aux (i : ℕ) (hi : i ∈ D) (hc : Y ≡ i [MOD 2^R]) : False :=
    hn (mem_image.mpr ⟨i,hi,hc.symm⟩)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact hy
    exact h.odd _ h'
  · intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact le_rfl
    exact (h.le _ h').trans he
  intro i hi j hj hh
  rcases mem_insert.mp hi with rfl|hii <;> rcases mem_insert.mp hj with rfl|hj
  · rfl
  · exact (aux _ hj hh).elim
  · exact (aux _ hii hh.symm).elim
  exact h.inj _ hii _ hj hh

theorem Shelf.decode (h : Shelf D R X) (hy : Odd y) (hx : Odd x)
    (hh : H ∈ D) (hi : I ∈ D) (hg : R ≤ g) (ht : R ≤ i)
    (he : 2^g*x+H = 2^i*y+I) : x = y ∧ g = i ∧ H = I := by
  have eq : H = I := h.inj _ hh _ hi ((shifted (x:=x) (H:=H) hg).symm.trans
    ((show _ ≡ _ [MOD 2^R] from congrArg (· % 2^R) he).trans (shifted ht)))
  subst I
  obtain ⟨e,e'⟩ := odd_shift hx hy (Nat.add_right_cancel he)
  exact ⟨e',e,rfl⟩

theorem Shelf.distinct (h : Shelf D R X) (hx : Odd x)
    (hh : H ∈ D) (hi : I ∈ D) (hg : R ≤ g) (ht : R ≤ i)
    (hg' : g < R+Q) (hi' : i < R+Q)
    (he : 2^g*x+H ≡ 2^i*x+I [MOD 2^(R+Q)]) : g = i ∧ H = I := by
  have eq : H = I := h.inj _ hh _ hi ((shifted (x:=x) (H:=H) hg).symm.trans
    ((he.of_dvd (Nat.pow_dvd_pow _ (Nat.le_add_right R Q))).trans (shifted ht)))
  subst I
  have e := Nat.ModEq.add_right_cancel' _ he
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy g i with l|l|l
  · exact (odd_gap_lt hx hg' l e).elim
  · exact l
  exact (odd_gap_lt hx hi' l e.symm).elim

def move (Y : ℕ) (p : ℕ × ℕ) := 2^p.2*Y+p.1

theorem Shelf.choices (h : Shelf D R X) (hy : Odd Y) (E : Finset ℕ)
    (extra : ℕ) (he : extra ≠ 0 → E.card = 0) :
    Many (D.card*Q-E.card) 1 fun T =>
      ∃ H ∈ D, ∃ g, R+extra ≤ g ∧ g < R+extra+Q ∧ T = 2^g*Y+H ∧
        T % 2^(R+Q) ∉ E.image (· % 2^(R+Q)) := by
  let F := (D ×ˢ Ico (R+extra) (R+extra+Q)).image (move Y)
  let A := E.image (· % 2^(R+Q))
  let f (z : ℕ) := z % 2^(R+Q)
  have read (z : ℕ) (hz : z ∈ F) : ∃ H ∈ D, ∃ g, R+extra ≤ g ∧ g < R+extra+Q ∧ z=2^g*Y+H := by
    obtain ⟨⟨H,g⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hh,hg⟩ := mem_product.mp hp
    exact ⟨_,hh,_,(mem_Ico.mp hg).1,(mem_Ico.mp hg).2,rfl⟩
  have hc : F.card = D.card*Q := by
    unfold F
    rw [card_image_of_injOn,card_product,Nat.card_Ico,Nat.add_sub_cancel_left]
    intro p hp q hq he
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
    have e := (h.decode hy hy hp₁ hq₁ ((Nat.le_add_right _ _).trans (mem_Ico.mp hp₂).1)
      ((Nat.le_add_right _ _).trans (mem_Ico.mp hq₂).1) he).2
    exact Prod.ext e.2 e.1
  let bad := F.filter fun z => f z ∈ A
  have hb : bad.card ≤ E.card := by
    by_cases hz : extra = 0
    · refine (card_le_card_of_injOn f (fun _ hx => (mem_filter.mp hx).2) ?_).trans
        (show A.card ≤ E.card from card_image_le)
      intro u hu v hv e
      obtain ⟨H,hh,g,hg,hg',rfl⟩ := read u (mem_filter.mp hu).1
      obtain ⟨I,hi,i,hi',hi'',rfl⟩ := read v (mem_filter.mp hv).1
      obtain ⟨rfl,rfl⟩ := h.distinct (Q:=Q) hy hh hi (by omega : R ≤ g) (by omega : R ≤ i)
        (by omega) (by omega) e
      rfl
    have eq := card_eq_zero.mp (he hz)
    simp [bad,A,eq]
  refine ⟨F \ bad,?_,?_⟩
  · rw [mul_one,card_sdiff_of_subset (show bad ⊆ F from filter_subset _ _),hc]
    omega
  intro z hz
  obtain ⟨hl,hr⟩ := mem_sdiff.mp hz
  obtain ⟨H,hh,g,hg,hg',hz⟩ := read z hl
  exact ⟨_,hh,_,hg,hg',hz,fun v => hr (mem_filter.mpr ⟨hl,v⟩)⟩

end ChainLengths
