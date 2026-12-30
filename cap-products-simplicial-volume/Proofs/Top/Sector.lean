module

public import Proofs.Top.Chart

/-! Split the punctured plane into two star-shaped sets with a two-piece overlap. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine

def blend (t : I) (x y : ℂ) := ((1-t.val:ℝ):ℂ)*x + (t.val:ℂ)*y

@[simp] lemma blend_zero (x y : ℂ) : blend 0 x y = x := by simp [blend]
@[simp] lemma blend_one (x y : ℂ) : blend 1 x y = y := by simp [blend]
lemma blend_re (t : I) (x y : ℂ) : (blend t x y).re = (1-t.val)*x.re + t.val*y.re := by simp [blend]
lemma blend_im (t : I) (x y : ℂ) : (blend t x y).im = (1-t.val)*x.im + t.val*y.im := by simp [blend]

def Star (U : Set ℂ) := ∃ y : ℂ, ∀ t : I, ∀ x ∈ U, blend t x y ∈ U

def puncture := {z : ℂ | z ≠ 0}
def above := {z : ℂ | z ≠ 0 ∧ -|z.re| ≤ z.im}
def below := {z : ℂ | z ≠ 0 ∧ z.im ≤ |z.re|}
def west := {z : ℂ | z.re < 0 ∧ |z.im| ≤ -z.re}
def east := {z : ℂ | 0 < z.re ∧ |z.im| ≤ z.re}

lemma star_univ : Star Set.univ := ⟨0,fun _ _ _ => trivial⟩

lemma rise (t : I) {a b : ℝ} (h : -|a| ≤ b) :
    -|(1-t.val)*a| ≤ (1-t.val)*b+t.val := by
  have p := sub_nonneg.mpr t.property.2
  rw [abs_mul,abs_of_nonneg p]
  linarith [mul_le_mul_of_nonneg_left h p,t.property.1]

lemma above_star : Star above := by
  refine ⟨Complex.I,fun t x h => ?_⟩
  have q := rise t h.2
  have a : (blend t x Complex.I).re = (1-t.val)*x.re := by simp [blend_re]
  have b : (blend t x Complex.I).im = (1-t.val)*x.im+t.val := by simp [blend_im]
  refine ⟨?_,by rw [a,b];exact q⟩
  intro e
  rw [e,Complex.zero_re] at a
  rw [e,Complex.zero_im] at b
  rcases mul_eq_zero.mp a.symm with r|r
  · rw [r,zero_mul] at b;linarith
  have l := h.2
  rw [r,abs_zero,neg_zero] at l
  have pos : 0 < x.im := lt_of_le_of_ne l (fun f => h.1 (Complex.ext r f.symm))
  rcases t.property.1.eq_or_lt with g|g
  · rw [←g] at b;linarith
  linarith [mul_nonneg (sub_nonneg.mpr t.property.2) l]

lemma below_star : Star below := by
  obtain ⟨y,h⟩ := above_star
  refine ⟨-y,fun t x e => ?_⟩
  have a : -x ∈ above := ⟨neg_ne_zero.mpr e.1,by simpa using e.2⟩
  have b := h t _ a
  have eq : blend t (-x) y = -blend t x (-y) := by unfold blend;ring
  rw [eq] at b
  exact ⟨by simpa using b.1,by simpa using b.2⟩

lemma east_star : Star east := by
  refine ⟨1,fun t x h => ?_⟩
  have p := sub_nonneg.mpr t.property.2
  have a : (blend t x 1).re = (1-t.val)*x.re+t.val := by simp [blend_re]
  have b : (blend t x 1).im = (1-t.val)*x.im := by simp [blend_im]
  constructor
  · rw [a]
    rcases t.property.1.eq_or_lt with e|e
    · simpa [←e] using h.1
    exact add_pos_of_nonneg_of_pos (mul_nonneg p h.1.le) e
  rw [a,b,abs_mul,abs_of_nonneg p]
  exact (mul_le_mul_of_nonneg_left h.2 p).trans (le_add_of_nonneg_right t.property.1)

lemma west_star : Star west := by
  obtain ⟨y,h⟩ := east_star
  refine ⟨-y,fun t x e => ?_⟩
  have a : -x ∈ east := ⟨by simpa using e.1,by simpa using e.2⟩
  have b := h t _ a
  have eq : blend t (-x) y = -blend t x (-y) := by unfold blend;ring
  rw [eq] at b
  exact ⟨by simpa using b.1,by simpa using b.2⟩

lemma plane_split : above ∪ below = puncture := by
  ext z
  simp only [Set.mem_union,above,below,puncture,Set.mem_ofPred_eq,←and_or_left]
  constructor
  · exact And.left
  intro u
  refine ⟨u,?_⟩
  rcases le_total z.im |z.re| with h|h
  · exact Or.inr h
  exact Or.inl (le_trans (neg_nonpos.mpr (abs_nonneg _)) ((abs_nonneg _).trans h))

lemma plane_overlap : above ∩ below = west ∪ east := by
  ext z
  constructor
  · intro h
    have q : |z.im| ≤ |z.re| := abs_le.mpr ⟨h.1.2,h.2.2⟩
    rcases lt_trichotomy z.re 0 with p|p|p
    · rw [abs_of_neg p] at q;exact .inl ⟨p,q⟩
    · rw [p,abs_zero,abs_nonpos_iff] at q
      exact (h.1.1 (Complex.ext p q)).elim
    rw [abs_of_pos p] at q;exact .inr ⟨p,q⟩
  rintro (h|h)
  · have u : z ≠ 0 := fun p => h.1.ne (by rw [p];rfl)
    have l := h.2
    rw [←abs_of_neg h.1] at l
    exact ⟨⟨u,(abs_le.mp l).1⟩,u,(abs_le.mp l).2⟩
  have u : z ≠ 0 := fun p => h.1.ne' (by rw [p];rfl)
  have l := h.2
  have p : |z.im| ≤ |z.re| := l.trans (le_abs_self _)
  exact ⟨⟨u,(abs_le.mp p).1⟩,u,(abs_le.mp p).2⟩

def clamp (z : ℂ) : ℂ := ⟨max |z.re| |z.im|, z.im⟩

lemma clamp_cont : Continuous clamp := by
  have q : clamp = fun z => ((max |z.re| |z.im|:ℝ):ℂ) + z.im * Complex.I := by
    funext z;apply Complex.ext <;> simp [clamp]
  rw [q];fun_prop

lemma clamp_mem {z : ℂ} (h : z ∈ above) : clamp z ∈ east := by
  refine ⟨?_,le_max_right _ _⟩
  change 0 < max |z.re| |z.im|
  by_contra! p
  rw [max_le_iff,abs_nonpos_iff,abs_nonpos_iff] at p
  exact h.1 (Complex.ext p.1 p.2)

lemma clamp_fix {z : ℂ} (h : z ∈ east) : clamp z = z := by
  apply Complex.ext
  · change max |z.re| |z.im| = z.re
    rw [abs_of_pos h.1,max_eq_left h.2]
  rfl

end Affine

end CapVolume.Top
