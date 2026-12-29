module

public import Proofs.Payload

/-! Send slow gates in increasing order of their first address. To read the
value at rank i it suffices to find a matched pair spanning rank i. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {B i j a b p v W k : ℕ} {S T : Finset ℕ} {u σ τ : ℕ → ℕ}

structure Permutes (S : Finset ℕ) (σ : ℕ → ℕ) : Prop where
  mem : ∀ i < S.card, σ i ∈ S
  inj : Set.InjOn σ ↑(range S.card)

theorem Permutes.image (h : Permutes S σ) : (range S.card).image σ = S := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact h.mem i (mem_range.mp hi)
  rw [card_image_of_injOn h.inj,card_range]

theorem Permutes.cross (h : Permutes S σ) (h' : Permutes S τ) (hi : i ∈ S) :
    ∃ j < S.card, σ j ≤ i ∧ i ≤ τ j := by
  by_contra! hno
  let V := (range S.card).filter (fun j => σ j ≤ i)
  have vs : V ⊆ range S.card := filter_subset _ _
  have sub : V.image τ ⊂ V.image σ := by
    have mem (j : ℕ) (hj : j ∈ S) (hle : j ≤ i) : j ∈ V.image σ := by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp (show j ∈ (range S.card).image σ by rw [h.image];exact hj)
      exact mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hle⟩,rfl⟩
    have lt (j : ℕ) (hj : j ∈ V.image τ) : j < i := by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
      exact hno l (mem_range.mp (vs hl)) (mem_filter.mp hl).2
    refine ⟨?_,fun q => (lt_irrefl i) (lt i (q (mem i hi le_rfl)))⟩
    intro j hj
    refine mem j ?_ (lt j hj).le
    rw [← h'.image]
    exact image_mono τ vs hj
  have hc := card_lt_card sub
  rw [card_image_of_injOn (h'.inj.mono vs),card_image_of_injOn (h.inj.mono vs)] at hc
  exact lt_irrefl _ hc

theorem arranged (h : S ⊆ range B) (u : ℕ → ℕ) :
    ∃ σ, Permutes S σ ∧ SortedTo (u ∘ σ) S.card := by
  let key (i : ℕ) := joinCode (B+1) i (u i)
  have inv (i : ℕ) (hi : i ∈ S) : key i % (B+1) = i := by
    have := mem_range.mp (h hi)
    rw [show key i = i+(B+1)*u i from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have hc : (S.image key).card = S.card := by
    apply card_image_of_injOn
    intro i hi j hj he
    rw [← inv i hi,he,inv j hj]
  let e := (S.image key).orderEmbOfFin hc
  let σ (i : ℕ) := if hi : i < S.card then e ⟨i,hi⟩ % (B+1) else 0
  have aux (i : ℕ) (hi : i < S.card) : σ i ∈ S ∧ key (σ i) = e ⟨i,hi⟩ := by
    obtain ⟨j,hj,hje⟩ := mem_image.mp ((S.image key).orderEmbOfFin_mem hc ⟨i,hi⟩)
    have hσ : σ i = j := by
      change key j = e ⟨i,hi⟩ at hje
      simp only [σ,dite_eq_left hi,← hje,inv j hj]
    rw [hσ]
    exact ⟨hj,hje⟩
  have quotient (i : ℕ) (hi : i < S.card) : (u ∘ σ) i = e ⟨i,hi⟩ / (B+1) := by
    have := mem_range.mp (h (aux i hi).1)
    rw [← (aux i hi).2,show key (σ i) = σ i+(B+1)*u (σ i) from rfl,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
    rfl
  refine ⟨σ,⟨fun i hi => (aux i hi).1,?_⟩,?_⟩
  · intro i hi j hj he
    have heq := (aux i (mem_range.mp hi)).2.symm.trans
      ((congrArg key he).trans (aux j (mem_range.mp hj)).2)
    exact congrArg Fin.val (e.injective heq)
  intro i j hij hj
  rw [quotient i (by omega),quotient j hj]
  exact Nat.div_le_div_right (e.monotone hij)

namespace Trace
variable (tr : Trace B)

noncomputable def order (k : ℕ) :=
  Classical.choose (arranged (show tr.slow k ⊆ range B from filter_subset _ _) tr.u)

theorem order_spec (k : ℕ) : Permutes (tr.slow k) (tr.order k) ∧
    SortedTo (tr.u ∘ tr.order k) (tr.slow k).card :=
  Classical.choose_spec (arranged (show tr.slow k ⊆ range B from filter_subset _ _) tr.u)

noncomputable def leftCode (k : ℕ) :=
  orderedCode (tr.slow k).card (tr.u ∘ tr.order k)

theorem left_lt (k : ℕ) : tr.leftCode k < 2^(B+B) := by
  have h : (tr.slow k).card ≤ B := by
    simpa only [card_range] using card_le_card (show tr.slow k ⊆ range B from filter_subset _ _)
  have bound : ∀ i < (tr.slow k).card, (tr.u ∘ tr.order k) i ≤ B := by
    intro i hi
    have l := mem_range.mp (mem_filter.mp ((tr.order_spec k).1.mem i hi)).1
    exact (tr.gate _ l).left.trans l.le
  exact (ordered_lt (tr.order_spec k).2 bound).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

noncomputable def rightCode (W k : ℕ) :=
  slots (range (tr.slow k).card) (16*W) (tr.payload W ∘ tr.order k)

theorem right_lt (hp : 0 < W) (hb : B+1 ≤ W) (k : ℕ) :
    tr.rightCode W k < (16*W)^(tr.slow k).card := by
  simpa only [rightCode,card_range] using slots_lt (S:=range (tr.slow k).card)
    (f:=tr.payload W ∘ tr.order k) (fun _ _ => tr.payload_lt hp hb _)

variable {tr} {tr' : Trace B}

theorem slow_cross (hp : 0 < W) (hb : B+1 ≤ W) (hs : tr.slow k = tr'.slow k)
    (hl : tr.leftCode k = tr'.leftCode k) (hr : tr.rightCode W k = tr'.rightCode W k)
    (hi : i ∈ tr.slow k) :
    ∃ a b, a ≤ i ∧ i ≤ b ∧ b < B ∧ tr.u a = tr'.u b ∧ tr.payload W a = tr'.payload W b := by
  have h := tr'.order_spec k
  rw [← hs] at h
  obtain ⟨j,hj,hlj,hrj⟩ := (tr.order_spec k).1.cross h.1 hi
  unfold leftCode at hl
  unfold rightCode at hr
  rw [← hs] at hl hr
  exact ⟨_,_,hlj,hrj,mem_range.mp (mem_filter.mp (h.1.mem _ hj)).1,
    ordered_inj (tr.order_spec k).2 h.2 hl j hj,
    slots_inj (f:=tr.payload W ∘ tr.order k) (g:=tr'.payload W ∘ tr'.order k)
      (fun _ _ => tr.payload_lt hp hb _) (fun _ _ => tr'.payload_lt hp hb _) hr j
      (mem_range.mpr hj)⟩

end Trace
end ChainLengths
