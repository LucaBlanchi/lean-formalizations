module
public import Proofs.Readout
public import Proofs.Separation
public import Mathlib.Data.Prod.Lex
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset

open Area

/-- Sign of the first nonzero coordinate. -/
def Leading {α : Type} [LinearOrder α] (f : α → ℤ) :=
  ∃ x, 0 < f x ∧ ∀ y, y < x → f y = 0

theorem leading_add {α : Type} [LinearOrder α] {f g : α → ℤ}
    (hf : Leading f) (hg : Leading g) : Leading (f+g) := by
  obtain ⟨x,hx,h⟩ := hf
  obtain ⟨y,hy,k⟩ := hg
  refine ⟨min x y, ?_, fun z hz => ?_⟩
  · rcases lt_trichotomy x y with hxy|rfl|hyx
    · simpa [min_eq_left hxy.le,k x hxy] using hx
    · simpa using add_pos hx hy
    · simpa [min_eq_right hyx.le,h y hyx] using hy
  · simp [h z (lt_min_iff.mp hz).1,k z (lt_min_iff.mp hz).2]

theorem leading_choice {α : Type} [LinearOrder α] {f : α → ℤ}
    (x : α) (hx : f x ≠ 0) (h : ∀ y, y < x → f y = 0) :
    Leading f ∨ Leading (-f) := by
  rcases hx.lt_or_gt with hx|hx
  · exact Or.inr ⟨x,by simpa using hx,fun y hy => by simp [h y hy]⟩
  · exact Or.inl ⟨x,hx,h⟩

def line (w : P) (v : ℤ ×ₗ ℤ) := current w (ofLex v)

theorem first_line {w : P} (hw : w ∈ D₁) (hn : current w ≠ 0) :
    Leading (line w) ∨ Leading (-line w) := by
  classical
  have hs := current_support hw
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hn
  have h : v ∈ hs.toFinset := hs.mem_toFinset.mpr hv
  obtain ⟨x,hx,minimal⟩ := exists_min_image hs.toFinset toLex ⟨v,h⟩
  apply leading_choice (toLex x) (show line w (toLex x) ≠ 0 from hs.mem_toFinset.mp hx)
  intro y hy
  by_contra h'
  exact hy.not_ge (minimal (ofLex y) (hs.mem_toFinset.mpr h'))

def zig (w : P) := 0 < i w ∨ i w = 0 ∧ 0 < j w

def levels (r : Bits) (w : P) (n : ℕ) := readZ r n w

def positive (r : Bits) (w : P) :=
  zig w ∨ w ∈ D₁ ∧ (Leading (line w) ∨ w ∈ D₂ ∧ Leading (levels r w))

theorem pos_mul {r : Bits} {w v : P} (hw : positive r w) (hv : positive r v) :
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
  have h : line (w*v) = line w + line v := by funext x; simp [line,current_mul hw hv]
  rw [h]
  rcases hw' with a|⟨a,b⟩ <;> rcases hv' with c|⟨c,d⟩
  · exact Or.inl (leading_add a c)
  · have z : line v = 0 := by funext x; simp [line,quiet c]
    exact Or.inl (by rwa [z,add_zero])
  · have z : line w = 0 := by funext x; simp [line,quiet a]
    exact Or.inl (by rwa [z,zero_add])
  · have e : levels r (w*v) = levels r w + levels r v := by
      funext n; exact read_mul r n a v
    exact Or.inr ⟨D₂.mul_mem a c, e.symm ▸ leading_add b d⟩


@[simp] theorem i_neg (w : P) : i w⁻¹ = -i w := by rw [← zpow_neg_one w,i_pow]; ring
@[simp] theorem j_neg (w : P) : j w⁻¹ = -j w := by rw [← zpow_neg_one w,j_pow]; ring

theorem pos_cj {r : Bits} {w : P} (hw : positive r w) (z : P) :
    positive r (cj z w) := by
  rcases hw with a|⟨a,b⟩
  · left; simp only [zig,cj,i_mul,j_mul,i_neg,j_neg] at *; omega
  refine Or.inr ⟨(derivedSeries_normal P 1).conj_mem _ a z,?_⟩
  rcases b with ⟨x,hx,h⟩|⟨b,c⟩
  · left
    refine ⟨toLex (ofLex x + index z),?_,?_⟩
    · simpa [line,current_cj a] using hx
    · intro y hy
      unfold line
      rw [current_cj a]
      apply h (toLex (ofLex y - index z))
      simp only [Prod.Lex.lt_iff,ofLex_toLex,Prod.fst_add,Prod.snd_add,
        Prod.fst_sub,Prod.snd_sub] at hy ⊢
      omega
  · refine Or.inr ⟨(derivedSeries_normal P 2).conj_mem _ b z,?_⟩
    have e : levels r (cj z w) = levels r w := funext fun n => read_cj r n b z
    rwa [e]

theorem pos_ne {r : Bits} {w : P} (hw : positive r w) : q r w ≠ 1 := by
  intro h
  obtain ⟨a,b⟩ := qkill.mp h
  have t := (coord_mem w).mp (derivedSeries_antitone P (by decide : 1 ≤ 2) a)
  rcases hw with c|⟨_,⟨v,hv,_⟩|⟨_,n,hn,_⟩⟩
  · unfold zig at c; omega
  · simp [line,quiet a] at hv
  · simp [levels,b n] at hn

theorem pos_cases {r : Bits} {w : P} (hw : q r w ≠ 1) :
    positive r w ∨ positive r w⁻¹ := by
  classical
  by_cases a : w ∈ D₁
  · by_cases h : current w = 0
    · have b := one_of_quiet a h
      have ex : ∃ n, levels r w n ≠ 0 := by
        by_contra! h'
        exact hw (qkill.mpr ⟨b,h'⟩)
      rcases leading_choice (Nat.find ex) (Nat.find_spec ex)
          (fun _ hy => not_not.mp (Nat.find_min ex hy)) with k|k
      · exact Or.inl (Or.inr ⟨a,Or.inr ⟨b,k⟩⟩)
      · have e : levels r w⁻¹ = -levels r w := funext fun n => read_inv r n b
        exact Or.inr (Or.inr ⟨D₁.inv_mem a,Or.inr ⟨D₂.inv_mem b,by rwa [e]⟩⟩)
    · rcases first_line a h with k|k
      · exact Or.inl (Or.inr ⟨a,Or.inl k⟩)
      · have e : line w⁻¹ = -line w := by funext v; simp [line,current_inv a]
        exact Or.inr (Or.inr ⟨D₁.inv_mem a,Or.inl (by rwa [e])⟩)
  · rw [coord_mem] at a
    have e : zig w ∨ zig w⁻¹ := by simp only [zig,i_neg,j_neg]; omega
    exact e.imp Or.inl Or.inl

end FiniteResidual
