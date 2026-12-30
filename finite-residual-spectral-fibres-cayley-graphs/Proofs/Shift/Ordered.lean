module
public import Proofs.Shift.Axis

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def positive (r : Colour) (w : P) :=
  zig w ∨ w ∈ D₁ ∧ (Leading (FiniteResidual.line w) ∨ w ∈ D₂ ∧ 0 < count r w)

theorem positive_mul {r : Colour} {w v : P} (hw : positive r w) (hv : positive r v) :
    positive r (w*v) := by
  rcases hw with hw|⟨hw,hw'⟩
  · left
    rcases hv with hv|⟨hv,-⟩
    · simp only [zig,i_mul,j_mul] at *; omega
    · rw [coord_mem] at hv
      simp only [zig,i_mul,j_mul] at *; omega
  rcases hv with hv|⟨hv,hv'⟩
  · left
    rw [coord_mem] at hw
    simp only [zig,i_mul,j_mul] at *; omega
  refine Or.inr ⟨D₁.mul_mem hw hv,?_⟩
  have h : FiniteResidual.line (w*v) = FiniteResidual.line w + FiniteResidual.line v := by funext x; simp [FiniteResidual.line,current_mul hw hv]
  rw [h]
  rcases hw' with a|⟨a,b⟩ <;> rcases hv' with c|⟨c,d⟩
  · exact Or.inl (leading_add a c)
  · have z : FiniteResidual.line v = 0 := by funext x; simp [FiniteResidual.line,quiet c]
    exact Or.inl (by rwa [z,add_zero])
  · have z : FiniteResidual.line w = 0 := by funext x; simp [FiniteResidual.line,quiet a]
    exact Or.inl (by rwa [z,zero_add])
  · exact Or.inr ⟨D₂.mul_mem a c, by rw [count_mul _ a c]; exact add_pos b d⟩

theorem pos_cj {r : Colour} {w : P} (hw : positive r w) (z : P) :
    positive r (cj z w) := by
  rcases hw with a|⟨a,b⟩
  · left; simp only [zig,cj,i_mul,j_mul,i_neg,j_neg] at *; omega
  refine Or.inr ⟨(derivedSeries_normal P 1).conj_mem _ a z,?_⟩
  rcases b with ⟨x,hx,h⟩|⟨b,c⟩
  · left
    refine ⟨toLex (ofLex x + index z),?_,?_⟩
    · simpa [FiniteResidual.line,current_cj a] using hx
    · intro y hy
      unfold FiniteResidual.line
      rw [current_cj a]
      apply h (toLex (ofLex y - index z))
      simp only [Prod.Lex.lt_iff,ofLex_toLex,Prod.fst_add,Prod.snd_add,
        Prod.fst_sub,Prod.snd_sub] at hy ⊢
      omega
  · refine Or.inr ⟨(derivedSeries_normal P 2).conj_mem _ b z,?_⟩
    rwa [count_cj r b]

theorem pos_ne {r : Colour} {w : P} (hw : positive r w) : qmap r 0 w ≠ 1 := by
  intro h
  obtain ⟨a,b⟩ := (killed r 0).mp h
  have t := (coord_mem w).mp (derivedSeries_antitone P (by decide : 1 ≤ 2) a)
  rcases hw with c|⟨_,⟨v,hv,_⟩|⟨_,hn⟩⟩
  · unfold zig at c; omega
  · simp [FiniteResidual.line,quiet a] at hv
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at b; simp at b;omega

theorem pos_cases {r : Colour} {w : P} (hw : qmap r 0 w ≠ 1) :
    positive r w ∨ positive r w⁻¹ := by
  classical
  by_cases a : w ∈ D₁
  · by_cases h : current w = 0
    · have b := one_of_quiet a h
      have he : count r w ≠ 0 := by
        intro h'
        exact hw ((killed r 0).mpr ⟨b,by simp [h']⟩)
      rcases lt_or_gt_of_ne he with k|k
      · exact Or.inr (Or.inr ⟨D₁.inv_mem a,Or.inr ⟨D₂.inv_mem b,by rw [count_inv r b]; omega⟩⟩)
      exact Or.inl (Or.inr ⟨a,Or.inr ⟨b,k⟩⟩)
    · rcases first_line a h with k|k
      · exact Or.inl (Or.inr ⟨a,Or.inl k⟩)
      · have e : FiniteResidual.line w⁻¹ = -FiniteResidual.line w := by funext v; simp [FiniteResidual.line,current_inv a]
        exact Or.inr (Or.inr ⟨D₁.inv_mem a,Or.inl (by rwa [e])⟩)
  · rw [coord_mem] at a
    have e : zig w ∨ zig w⁻¹ := by simp only [zig,i_neg,j_neg]; omega
    exact e.imp Or.inl Or.inl


def cone (r : Colour) (x : J r 0) := ∃ w, qmap r 0 w = x ∧ positive r w

theorem bi_model (r : Colour) : Bi (J r 0) := by
  refine ⟨fun x y => cone r (x⁻¹*y),?_,?_,?_,?_⟩
  · intro x
    rintro ⟨w,h,k⟩
    exact pos_ne k (h.trans (inv_mul_cancel x))
  · rintro x y z ⟨w,h,k⟩ ⟨v,a,b⟩
    exact ⟨w*v,by rw [map_mul,h,a]; group,positive_mul k b⟩
  · intro x y h
    obtain ⟨w,hw⟩ := surj r 0 (x⁻¹*y)
    rcases pos_cases (show qmap r 0 w ≠ 1 by rw [hw,ne_eq,inv_mul_eq_one]; exact h) with t|t
    · exact Or.inl ⟨w,hw,t⟩
    · exact Or.inr ⟨w⁻¹,by rw [map_inv,hw]; group,t⟩
  · rintro a x y ⟨w,h,k⟩
    obtain ⟨v,hv⟩ := surj r 0 a⁻¹
    exact ⟨⟨w,by rw [h]; group,k⟩,
      ⟨cj v w,by unfold cj; rw [map_mul,map_mul,map_inv,h,hv]; group,pos_cj k v⟩⟩

end FiniteResidual.Shift
