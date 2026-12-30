module

public import Proofs.Persistent.Adjust

/-! Recover coordinates of a product from its binary places. Labels in
different perturbations use disjoint ranges except for identical labels. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {U A D E : Label} {w k s R M : ℕ} {I : Finset ℕ} {V P Q : Coord → ℕ}

lemma Near.matching (p : Near P (packed V k) U w) (q : Near Q (packed V k) U w)
    (incl : U ⊆ axes (range k)) (room : 20*radius s+1 ≤ w)
    (a : A ⊆ U) (d : D ⊆ U) (l : total P A ≤ total Q D + s)
    (t : total Q D ≤ total P A + s) : A = D := by
  have large : 20*s+1 ≤ w := by have : 0 ≤ (2:ℕ)^(6*s) := Nat.zero_le _;unfold radius at room;omega
  have := p A a
  have := q D d
  have e : total (packed V k) A = total (packed V k) D := by
    apply close_multiple (w:=w) (by omega) <;> omega
  have aux (H : Label) : total (fun u => w*packed V k u) H = w*total (packed V k) H :=
    (mul_sum H _ _).symm
  have b := separated (Subset.refl (range k)) (s:=s) (K:=w) (by omega) V
    A (a.trans incl) ∅ (empty_subset _) D (d.trans incl) ∅ (empty_subset _)
    (by rw [aux,total_empty,aux,e];omega) (by rw [aux,total_empty,aux,e];omega)
  apply bit_ext
  simpa using b

lemma Board.same_digits (b c : Board) (e : b.n = c.n) (a : A ∈ b.labels) :
    ∃ D ∈ c.labels, c.place D = b.place A := by
  have eq : b.labels.image b.place = c.labels.image c.place := by
    apply Finset.geomSum_injective (show 2 ≤ 2 from le_rfl)
    dsimp only
    rw [sum_image b.injective,sum_image c.injective]
    rw [b.expansion,c.expansion] at e
    exact e
  exact mem_image.mp (eq ▸ mem_image_of_mem b.place a : b.place A ∈ c.labels.image c.place)

lemma identify (a : Padded P I E s R M) (b : Padded Q I E s R M)
    (p : Near P (packed V k) (actors I E) w) (q : Near Q (packed V k) (actors I E) w)
    (incl : actors I E ⊆ axes (range k)) (room : 20*radius s+1 ≤ w)
    (t : top P I E = top Q I E) (e : integer P I E = integer Q I E) :
    ∀ u ∈ actors I E, P u = Q u := by
  intro u hu
  obtain ⟨D,d,g⟩ := a.board.same_digits b.board e (a.single hu)
  have f : total Q D ≤ top Q I E + bonus I D := b.board.fits _ d
  have h : total P {u} ≤ top P I E + bonus I {u} := a.board.fits _ (a.single hu)
  have r : bonus I D ≤ s := b.board.bound _ d
  change top Q I E + bonus I D - total Q D = top P I E + bonus I {u} - total P {u} at g
  rw [bonus_single] at g h
  have v := p.matching q incl room (singleton_subset_iff.mpr hu) (b.member.mp d).1
    (by omega) (by omega)
  subst D
  rw [bonus_single] at f g
  rw [total_single] at f g h
  rw [total_single] at g
  omega

end ChainLengths.Gains
