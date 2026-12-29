module

public import Proofs.DiagonalCancel

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {B : Type} [Group B] {n : ℕ}
    {i j : I} {f : C B (n+3)} {t : Fin (n+3) → Q B} {a b : Fin (n+3)}

def patch (i : I) (t : Fin (n+3) → Q B) (a r : Fin (n+3)) :=
  ∀ x y, x ≠ a → x ≠ r → y ≠ a → y ≠ r → same i (t x) (t y)

theorem supported (h : beta i f (face t a) ≠ 0) : ∃ r, patch i t a r := by
  obtain ⟨k,hk⟩ := beta_nonzero h
  refine ⟨a.succAbove k,?_⟩
  intro x y hx xr hy yr
  obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq hx
  obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq hy
  exact face_same (segment_ne hk).1 (fun e => xr (congrArg _ e)) (fun e => yr (congrArg _ e))

theorem same_pair (hn : 1 ≤ n) (h : beta i f (face t a) ≠ 0) :
    ∃ x y, x ≠ y ∧ same i (t x) (t y) := by
  obtain ⟨x,y,hxy,he⟩ := beta_pair hn h
  exact ⟨_,_,fun e => hxy (Fin.succAbove_right_injective e),he⟩

theorem big_same (hn : 2 ≤ n) (ha : alternating f) (h : beta i f (face t a) ≠ 0)
    (h' : beta j f (face t b) ≠ 0) : i = j := by
  obtain ⟨r,hr⟩ := supported h'
  obtain ⟨k,hk⟩ := beta_nonzero h
  obtain ⟨x,y,hx,hy,hxy⟩ := avoid_two [a,b,r] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx hy
  obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq hx.1
  obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq hy.1
  exact other_equal ha hk (fun e => hxy (congrArg _ e))
    (hr _ _ hx.2.1 hx.2.2 hy.2.1 hy.2.2)

/-- A different face of the same type forces a peripheral tuple
unless its omitted index was the original outsider. -/
theorem patch_merge (hn : 2 ≤ n) {r s : Fin (n+3)} (h : patch i t a r)
    (h' : patch i t b s) (hba : b ≠ a) (hbr : b ≠ r) : ∃ c, inside i (face t c) := by
  obtain ⟨z,hz⟩ := avoid [a,r,b,s] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hz
  have he (x) (hx : x ≠ s) : same i (t x) (t z) := by
    by_cases hxb : x = b
    · subst x
      exact h _ _ hba hbr hz.1 hz.2.1
    exact h' _ _ hxb hx hz.2.2.1 hz.2.2.2
  exact ⟨s,fun x y => (he _ (s.succAbove_ne x)).trans (he _ (s.succAbove_ne y)).symm⟩

theorem active_bound (hn : 2 ≤ n) (ht : ∀ i c, ¬ inside i (face t c))
    (h : beta i f (face t a) ≠ 0) (hall : ∀ b j, beta j f (face t b) ≠ 0 → i = j) :
    ∃ r, ∀ b, b ≠ a → b ≠ r → ∀ j, beta j f (face t b) = 0 := by
  obtain ⟨r,hr⟩ := supported h
  refine ⟨r,?_⟩
  intro b ha hb j
  by_contra h'
  obtain rfl := hall b j h'
  obtain ⟨s,hs⟩ := supported h'
  obtain ⟨c,hc⟩ := patch_merge hn hr hs ha hb
  exact ht _ _ hc

end
end ZeroSeminorm.Diagonal
