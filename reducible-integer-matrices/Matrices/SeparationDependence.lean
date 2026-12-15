module

public import Matrices.BlockRecursion
public import Matrices.SeparationOrder

@[expose] public section


/-! Locality of upper block conjugation in order of increasing separation. -/
namespace Matrices
open Finset

variable {K : Type*} [Ring K] {r : ℕ} {m : Fin r → ℕ}

abbrev BlockFamily (m : Fin r → ℕ) (K : Type*) :=
  ∀ i j, Matrix (Fin (m i)) (Fin (m j)) K

def blockShift (U M N : BlockFamily m K) (i j : Fin r) :=
  ∑ k ∈ Ioo i j, (U i k * M k j - N i k * U k j)

structure BlockRecurs (U M N : BlockFamily m K) : Prop where
  diag : ∀ i, N i i = M i i
  upper : ∀ i j, i < j →
    N i j = M i j + U i j * M j j - M i i * U i j + blockShift U M N i j

variable {U M N U' M' N' : BlockFamily m K}

theorem blockRecurs_of_mul
    (hU : ∀ i j, j < i → U i j = 0)
    (hM : ∀ i j, j < i → M i j = 0)
    (hN : ∀ i j, j < i → N i j = 0)
    (hdiag : ∀ i, U i i = 1)
    (hmul : ∀ i j, (∑ k, U i k * M k j) = ∑ k, N i k * U k j) :
    BlockRecurs U M N :=
  ⟨block_recursion_diag hU hM hN hdiag hmul, fun _ _ => block_recursion hU hM hN hdiag hmul⟩

/-- Agreement below separation d, including diagonal blocks for d positive. -/
def AgreeBelow (U M U' M' : BlockFamily m K) (d : ℕ) : Prop :=
  ∀ i j : Fin r, i ≤ j → j.val - i.val < d → U i j = U' i j ∧ M i j = M' i j

theorem BlockRecurs.congr (h : BlockRecurs U M N) (h' : BlockRecurs U' M' N')
    {d : ℕ} (he : AgreeBelow U M U' M' d) (i j : Fin r) (hij : i ≤ j)
    (hd : j.val - i.val < d) : N i j = N' i j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases hij.eq_or_lt with heq | hij
    · subst j
      rw [h.diag, h'.diag, (he _ _ le_rfl hd).2]
    rw [h.upper i j hij, h'.upper i j hij, (he i j hij.le hd).1, (he i j hij.le hd).2,
      (he i i le_rfl (by omega)).2, (he j j le_rfl (by omega)).2]
    congr 1
    apply sum_congr rfl
    intro k hk
    obtain ⟨hik,hkj⟩ := mem_Ioo.mp hk
    rw [(he i k hik.le (by omega)).1, (he k j hkj.le (by omega)).2,
      ih k hkj hik.le (by omega), (he k j hkj.le (by omega)).1]

theorem BlockRecurs.shift_congr (h : BlockRecurs U M N) (h' : BlockRecurs U' M' N')
    {i j : Fin r} (he : AgreeBelow U M U' M' (j.val - i.val)) :
    blockShift U M N i j = blockShift U' M' N' i j := by
  apply sum_congr rfl
  intro k hk
  obtain ⟨hik,hkj⟩ := mem_Ioo.mp hk
  obtain ⟨hl,hr⟩ := separation_split hik hkj
  rw [(he i k hik.le hl).1, (he k j hkj.le hr).2, h.congr h' he i k hik.le hl,
    (he k j hkj.le hr).1]

end Matrices
