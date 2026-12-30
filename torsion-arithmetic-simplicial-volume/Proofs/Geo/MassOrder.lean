module

public import Proofs.Geo.Tangents

/-! A finite positive combination of hinge functions interpolates the exponential. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

open Real

variable (f : I → ℝ) (g : J → ℝ) (h : ∀ t : ℝ, 0 < t →
    ∑ i, excess t (f i) ≤ ∑ j, excess t (g j))

include h
lemma interpolate_mass (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ (y : ℝ) (P : ℝ → ℝ), 0 ≤ y ∧ (y = 0 ∨ y ∈ s) ∧
      (∀ x ∈ s, x ≤ y ∧ P x = x) ∧ (∀ x, 0 ≤ x → P x ≤ x) ∧ P 0 = 0 ∧
      (∀ x, y ≤ x → P x = tangent y x) ∧
      ∑ i, P (f i) ≤ ∑ j, P (g j) := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨0,fun _ => 0,le_rfl,Or.inl rfl,by simp [tangent]⟩
  | insert b s u ih =>
    have hb := hs b (mem_insert_self _ _)
    obtain ⟨y,P,hy,r,a,e,q,l,m⟩ := ih (fun x hx => hs x (mem_insert_of_mem hx))
    have yb : y < b := r.elim (fun v => v.symm ▸ hb) (u y)
    obtain ⟨t,ht,yt,tb,z⟩ := break_point hy yb
    let Q := fun x => P x + (b-y)*excess t x
    have low (x : ℝ) (hx : x ≤ y) : Q x = P x := by
      unfold Q excess
      rw [max_eq_left ((div_le_one ht).mpr (hx.trans yt)),log_one,mul_zero,add_zero]
    have high (x : ℝ) (hx : b ≤ x) : Q x = tangent b x := by
      unfold Q
      have g := mul_nonneg (sub_pos.mpr yb).le (sub_nonneg.mpr
        ((log_le_log_iff ht (hb.trans_le hx)).mpr (tb.trans hx)))
      rw [l _ (yb.le.trans hx),excess,max_eq_right ((one_le_div ht).mpr (tb.trans hx)),
        log_div (hb.trans_le hx).ne' ht.ne']
      have r := z x (hb.trans_le hx)
      rw [excess,max_eq_right ((one_le_div ht).mpr (tb.trans hx)),
        log_div (hb.trans_le hx).ne' ht.ne'] at r
      rcases le_total (tangent y x) (tangent b x) with j|j
      · rwa [max_eq_right j] at r
      rw [max_eq_left j] at r
      have yy := tangent_le hb hy
      by_cases w : t = x
      · have : b = x := le_antisymm hx (w ▸ tb)
        rw [←this] at j r ⊢
        rw [tangent_self] at j ⊢
        linarith
      have := mul_pos (sub_pos.mpr yb) (sub_pos.mpr ((log_lt_log_iff ht (hb.trans_le hx)).mpr
        (lt_of_le_of_ne (tb.trans hx) w)))
      linarith
    refine ⟨b,Q,hb.le,Or.inr (mem_insert_self _ _),?_,?_,(low _ hy).trans q,high,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨le_rfl,(high _ le_rfl).trans (tangent_self _)⟩
      exact ⟨(u x hx).le,(low _ (a x hx).1).trans (a x hx).2⟩
    · intro x hx
      rcases le_or_gt x y with v|v
      · exact (low x v).trans_le (e x hx)
      unfold Q
      rw [l x v.le,z x (hy.trans_lt v)]
      exact max_le (tangent_le (hy.trans_lt v) hy) (tangent_le (hy.trans_lt v) hb.le)
    simp only [Q,sum_add_distrib,←mul_sum]
    exact add_le_add m (mul_le_mul_of_nonneg_left (h t ht) (sub_pos.mpr yb).le)

lemma majorized (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    ∑ i, f i ≤ ∑ j, g j := by
  let s := (univ.image f).filter (0 < ·)
  obtain ⟨y,P,_,_,e,b,q,_,m⟩ := interpolate_mass f g h s (fun _ hx => (mem_filter.mp hx).2)
  apply le_trans _ (m.trans (sum_le_sum (fun j _ => b _ (hg j))))
  apply sum_le_sum
  intro i _
  rcases (hf i).eq_or_lt with u|u
  · rw [←u,q]
  exact (e _ (mem_filter.mpr ⟨mem_image_of_mem f (mem_univ i),u⟩)).2.ge

end CapVolume
