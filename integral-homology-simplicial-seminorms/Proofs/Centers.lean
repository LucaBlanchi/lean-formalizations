module

public import Proofs.Visibility
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace ZeroSeminorm.Diagonal.Amalgam

open scoped Classical
noncomputable section

variable {G : Type} [Group G] {P : Bool → Subgroup G} {n : ℕ}

abbrev Centers (P : Bool → Subgroup G) := G ⧸ P false

def frame (p : Centers P) (t : Fin n → G) : Fin n → G := shift p.out t

theorem frame_eq (p q : Centers P) (t : Fin n → G) :
    frame q t = shift (p.out⁻¹*q.out) (frame p t) := by
  funext i
  simp [frame,shift,mul_assoc]

theorem different {p q : Centers P} (h : p ≠ q) : p.out⁻¹ * q.out ∉ P false := by
  intro he
  apply h
  exact (QuotientGroup.out_eq' p).symm.trans ((QuotientGroup.eq.mpr he).trans (QuotientGroup.out_eq' q))

theorem unique_center (hp : FreePair P) (hn : 3 ≤ n) {t : Fin n → G} {p q : Centers P}
    (h₁ : sep P (frame p t)) (h₂ : strong P (frame q t)) : p=q := by
  by_contra h
  rw [frame_eq p q] at h₂
  exact not_strong hp (different h) hn h₁ h₂

theorem centers_cover (hp : FreePair P) (hn : 3 ≤ n) (t : Fin n → G) :
    ∃ s : Finset (Centers P), s.card ≤ n+1 ∧ ∀ q, visible P (frame q t) → q ∈ s := by
  by_cases h : ∃ p : Centers P, sep P (frame p t)
  · obtain ⟨p,hp'⟩ := h
    let label := fun i => p.out • dir P (frame p t i)
    refine ⟨insert p (Finset.univ.image label),?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_image_le).trans (by simp)) 1)
    intro q hq
    by_cases he : p=q
    · simp [he]
    rw [frame_eq p q] at hq
    obtain ⟨i,hi⟩ := direction hp (different he) hn hp' hq
    refine Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩))
    unfold label
    rw [hi]
    change (↑(p.out * (p.out⁻¹ * q.out)) : Centers P) = _
    rw [mul_inv_cancel_left]
    exact QuotientGroup.out_eq' q
  exact ⟨∅,by simp,fun q hq => (h ⟨q,hq.1⟩).elim⟩

theorem blocked (hp : FreePair P) {q : Centers P} (hq : q ≠ ↑(1:G))
    {t : Fin n → G} {i j : Fin n} (hne : i ≠ j) (hi : t i ∈ P false) (hj : t j ∈ P false) :
    ¬ sep P (frame q t) := by
  have hh : q.out⁻¹ ∉ P false := by
    intro he
    apply hq
    rw [← QuotientGroup.out_eq' q,QuotientGroup.eq,mul_one]
    exact he
  exact fun hs => hne (hs ((constant_right hp hh hi).trans (constant_right hp hh hj).symm))

end
end ZeroSeminorm.Diagonal.Amalgam
