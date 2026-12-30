module

public import Proofs.TightFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selection without replacement. Averaging over the remaining rows
allows a barrier with constant step size. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Barrier
open Finset
open scoped Classical
variable {W I : Type} [Fintype W] [Fintype I] [Nonempty I] {G H : Op W}
  {u : I → Vec W} {S : Finset I} {b δ M : ℝ}

theorem select_row (h : Tight u) (k : Inverse (gap u S b) G)
    (hb : (#S:ℝ)/Fintype.card I < b) (hd : 0 < δ)
    (he : 0 < M-tr G) (hg : δ * size G ≤ M-tr G)
    (hsl : 1-(#S:ℝ)/Fintype.card I <
      δ * ((Fintype.card I:ℝ)-#S - ((1-b)*tr G + Fintype.card W))) :
    ∃ i ∉ S,∃ L,Inverse (gap u (Insert.insert i S) b) L ∧ tr L ≤ M := by
  let d := M-tr G
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by unfold n;positivity
  have hs : (#(Sᶜ):ℝ) = n - #S := by rw [card_compl,Nat.cast_sub (card_le_univ _)]
  have hs' : 0 ≤ 1 - (#S:ℝ)/n := sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by
    rw [one_mul];unfold n;exact_mod_cast card_le_univ S))
  have hz : (∑ i ∈ Sᶜ, (inner (G (u i)) (G (u i)) + d * inner (G (u i)) (u i))) <
      ∑ _ ∈ Sᶜ,d := by
    rw [sum_add_distrib,←mul_sum,h.first k,sum_const,nsmul_eq_mul,hs]
    have h₀ := mul_lt_mul_of_pos_right hsl he
    have h₁ := mul_le_mul_of_nonneg_left hg hs'
    apply lt_of_mul_lt_mul_left _ hd.le
    unfold n d at *
    linarith only [mul_le_mul_of_nonneg_left (h.second k hb) hd.le,h₀,h₁]
  obtain ⟨i,hi,hu⟩ := exists_lt_of_sum_lt hz
  have hx : i ∉ S := mem_compl.mp hi
  have hl : inner (G (u i)) (u i) < 1 := by
    apply lt_of_mul_lt_mul_left _ he.le
    unfold d at hu;linarith [pos (G (u i))]
  obtain ⟨L,hL,htr⟩ := k.remove hl
  refine ⟨i,hx,L,?_,?_⟩
  · have eq : gap u (Insert.insert i S) b = gap u S b - beam (u i) := by
      rw [gap,gap,sum_insert hx];abel
    rwa [eq]
  rw [htr,add_comm,←le_sub_iff_add_le,div_le_iff₀ (sub_pos.mpr hl)]
  unfold d at hu;linarith

theorem scalar_step {n k a z m y : ℝ} (hn : 0 < n) (hk : k < n)
    (hm : 0 ≤ M) (he : m = M*a) (hy : y ≤ M) (hh : z ≤ 1)
    (hz : a+k/n ≤ z) (hd : 0 < δ) (had : 1 < δ*(n-M)) :
    1-k/n < δ*(n-k-((1-z)*y+m)) := by
  have ha : 0 < 1-k/n := sub_pos.mpr ((div_lt_one hn).mpr hk)
  have e : (1-z)*y+m ≤ (1-k/n)*M := by
    linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hh),
      mul_le_mul_of_nonneg_right hz hm,he]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left e (n-k)) hd.le)
  have eq : n-k-(1-k/n)*M = (1-k/n)*(n-M) := by field_simp
  rw [eq,mul_left_comm]
  exact lt_mul_of_one_lt_right ha had

end ParityComposition.Barrier
