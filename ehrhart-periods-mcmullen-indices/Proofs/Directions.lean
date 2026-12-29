module

public import Proofs.Slices
import Mathlib.Tactic.Linarith

/-! A lattice direction that is primitive for an elementary shear.
The two uses of arbitrarily large parameters correspond to choosing
the integral shear and then separating finitely many copies. -/

@[expose] public section
namespace EhrhartCaps
open Set Filter

variable {ι : Type}
def Reach (C : Cut ι) (w : ι → ℝ) :=
  ∀ x : ι → ℝ, ∀ᶠ u : ℝ in atTop, x + u • w ∈ C.beyond

def Deep (C : Cut ι) (w : ι → ℝ) :=
  ∀ x : ι → ℝ, ∀ᶠ u : ℝ in atTop, Reach C (x + u • w)

namespace Cross
variable [Fintype ι] {a j : ℕ} {c : Cone} (S : Cross a c ι)

def Clear (r : ℝ) (x : Fin j → ℝ) := 0 < r ∧ ∀ i, -r < x i ∧ x i < r

omit [Fintype ι] in
theorem clear_ray {r : ℝ} {w : Fin j → ℝ} (h : Clear r w) (t : ℝ) (x : Fin j → ℝ) :
    ∀ᶠ u : ℝ in atTop, Clear (t+u*r) (x+u • w) := by
  refine (affine_eventually r t h.1).and (eventually_all.mpr fun i => ?_)
  filter_upwards [affine_eventually (w i + r) (x i + t) (by linarith [(h.2 i).1]),
                  affine_eventually (r-w i) (t-x i) (by linarith [(h.2 i).2])] with u hu hv
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith

def speed (a : ℕ) (x : Space j ι) := -((a:ℝ)+1)*x none

theorem reach {w : Space j ι} (h : Clear (speed a w) (outX w))
    (h' : outY w ∈ S.strict (speed a w)) : Reach (S.raw j) w := by
  intro x
  filter_upwards [clear_ray h (depth a x) (outX x), S.ray h' (depth a x) (outY x),
    affine_eventually _ (depth a x - (a:ℝ)^2) h.1] with u hu hv ht
  have e : depth a (x+u • w) = depth a x + u*speed a w := by
    simp only [depth,speed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change (_ ∧ _) ∧ 0 < depth a _ - _
  rw [e]
  refine ⟨⟨?_,?_⟩,by linarith⟩
  · intro i
    change -_ ≤ (outX x + u • outX w) i ∧ (outX x + u • outX w) i ≤ _
    exact ⟨(hu.2 i).1.le,by linarith [(hu.2 i).2]⟩
  · exact S.incl hv

theorem deep {w : Space j ι} (h : Clear (speed a w) (outX w))
    (h' : outY w ∈ S.strict (speed a w)) : Deep (S.raw j) w := by
  intro x
  filter_upwards [clear_ray h (speed a x) (outX x), S.ray h' (speed a x) (outY x)] with u hu hv
  have e : speed a (x+u • w) = speed a x + u*speed a w := by
    simp only [speed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply S.reach
  · rw [e];exact hu
  · rw [e];exact hv

theorem deep_integral (j : ℕ) (h : 2 ≤ j+c.rank) :
    ∃ (i : Fin j ⊕ ι) (w : Space j ι), Grid w ∧ w (some i) = 1 ∧ Deep (S.raw j) w := by
  obtain ⟨y,hy,hi,he⟩ := S.axis
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 r)
  have hn : (N:ℝ) ≤ ((a:ℝ)+1)*N := by nlinarith [show 0 ≤ (a:ℝ)*N by positivity]
  let w := push (-(N:ℝ)) (glue ((fun _ : Fin j => (1:ℝ)),y))
  have ew : speed a w = ((a:ℝ)+1)*N := by simp [speed,w];ring
  have hw : Deep (S.raw j) w := by
    apply S.deep
    · rw [ew]
      have h : 1 < ((a:ℝ)+1)*N := ((le_max_left _ _).trans_lt hN).trans_le hn
      refine ⟨by linarith,fun i => ?_⟩
      change -_ < 1 ∧ 1 < _
      exact ⟨by linarith,h⟩
    · rw [ew]
      exact hr _ (((le_max_right _ _).trans_lt hN).le.trans hn)
  have g : Grid w := by
    apply grid_push ⟨-(N:ℤ),by simp⟩
    rintro (i|i)
    · exact ⟨1,by simp⟩
    · exact hy i
  by_cases hj : 0 < j
  · exact ⟨.inl ⟨0,hj⟩,w,g,rfl,hw⟩
  have hp := S.dim
  obtain ⟨i,e⟩ := hi (Fintype.card_pos_iff.mp (by omega))
  exact ⟨.inr i,w,g,e,hw⟩

end Cross
end EhrhartCaps
