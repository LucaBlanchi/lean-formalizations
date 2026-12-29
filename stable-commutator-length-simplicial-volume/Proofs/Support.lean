module
public import Proofs.Euclidean
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Lattice
open Set
variable {I : Type*}

def body (u : I → V) (r : I → ℝ) : Set V :=
  {z | dot z z ≤ 1 ∧ ∀ i, |dot (u i) z| ≤ r i}

def height (K : Set V) (w : V) := sSup ((fun z => |dot w z|) '' K)

theorem upper (K : Set V) (h : K.Nonempty) (x : V) (b : ℝ)
    (test : ∀ z ∈ K, |dot x z| ≤ b) : height K x ≤ b :=
  csSup_le (h.image _) (by rintro _ ⟨z,hz,rfl⟩; exact test z hz)

theorem lower {K : Set V} (h : ∀ z ∈ K, dot z z ≤ 1) (x : V) {z : V}
    (hz : z ∈ K) : |dot x z| ≤ height K x := by
  apply le_csSup _ (mem_image_of_mem _ hz)
  refine ⟨∑ i, |x i|,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  have e : |v i| ≤ 1 := by nlinarith [(coord_sq v i).trans (h v hv),sq_abs (v i)]
  exact mul_le_of_le_one_right (abs_nonneg _) e

def support (K : Set V) (h : K.Nonempty) (hb : ∀ z ∈ K, dot z z ≤ 1) : Seminorm ℝ V :=
  Seminorm.of (height K) (by
    intro x y
    apply upper _ h
    intro z hz
    rw [dot_add]
    exact (abs_add_le _ _).trans (add_le_add (lower hb _ hz) (lower hb _ hz)))
    (by
      intro c x
      rw [Real.norm_eq_abs]
      apply le_antisymm
      · apply upper _ h
        intro z hz
        rw [dot_smul,abs_mul]
        exact mul_le_mul_of_nonneg_left (lower hb x hz) (abs_nonneg _)
      · by_cases hc : c = 0
        · subst c
          obtain ⟨z,hz⟩ := h
          simpa [dot] using lower hb ((0:ℝ) • x) hz
        rw [mul_comm,← le_div_iff₀ (abs_pos.mpr hc)]
        apply upper _ h
        intro z hz
        rw [le_div_iff₀ (abs_pos.mpr hc),mul_comm]
        simpa [abs_mul] using lower hb (c • x) hz)

structure Cuts (I : Type*) where
  u : I → V
  r : I → ℝ
  unit : ∀ i, dot (u i) (u i) = 1
  lo : ∀ i, 1/2 ≤ r i
  hi : ∀ i, r i ≤ 1
  apart : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ r i

namespace Cuts
variable (C : Cuts I)

theorem inside {v : V} (h : dot v v = 1) : (1/2:ℝ) • v ∈ body C.u C.r := by
  constructor
  · rw [dot_smul,dot_scale,h]; norm_num
  · intro i
    rw [dot_scale,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_of_le_one_right (by norm_num) (dot_le (C.unit i) h)).trans (C.lo i)

theorem witness (j : I) : C.r j • C.u j ∈ body C.u C.r := by
  have hn : 0 ≤ C.r j := (by norm_num : (0:ℝ) ≤ 1/2).trans (C.lo _)
  constructor
  · rw [dot_smul,dot_scale,C.unit,mul_one]
    exact (mul_le_of_le_one_right hn (C.hi _)).trans (C.hi _)
  · intro i
    rw [dot_scale,abs_mul,abs_of_nonneg hn]
    by_cases h : i = j
    · subst j; rw [C.unit,abs_one,mul_one]
    exact (mul_le_of_le_one_left (abs_nonneg _) (C.hi j)).trans (C.apart i j h)

theorem nonempty : (body C.u C.r).Nonempty :=
  ⟨0,by simp [body,dot]; intro i; linarith [C.lo i]⟩

def norm : Seminorm ℝ V := support _ C.nonempty (fun _ hz => hz.1)

theorem norm_value (i : I) : C.norm (C.u i) = C.r i := by
  apply le_antisymm
  · exact upper _ C.nonempty _ _ (fun z hz => hz.2 i)
  · have h := lower (K := body C.u C.r) (fun _ hz => hz.1) (C.u i) (C.witness i)
    rw [dot_scale,C.unit,mul_one,abs_of_nonneg (by linarith [C.lo i] : 0 ≤ C.r i)] at h
    exact h

theorem norm_pos {w : V} (hw : w ≠ 0) : 0 < C.norm w := by
  have h := len_pos hw
  have e := lower (K := body C.u C.r) (fun _ hz => hz.1) w (C.inside (dir_unit w h))
  have g : dot w (direction w) = len w := by
    calc
      _ = dot (len w • direction w) (direction w) := by rw [dir_eq _ h]
      _ = len w := by rw [dot_smul,dir_unit w h,mul_one]
  rw [dot_scale,g] at e
  exact lt_of_lt_of_le (by positivity) e

end Cuts
end DiagonalAmalgam.Lattice
