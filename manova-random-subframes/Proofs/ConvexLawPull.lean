module

public import Proofs.ConvexLawPush
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace ConvexLaw
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B Z : Mat ι} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}

def unpack (L y : ℝ) := min y (unitize L) / (1 - min y (unitize L))

theorem unpack_ok (hl : 0 ≤ L) :
    ContinuousOn (unpack L) (Set.Icc (0:ℝ) 1) ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ unpack L x := by
  have hh (x : ℝ) : 0 < 1 - min x (unitize L) := by
    refine sub_pos.mpr ((min_le_right ..).trans_lt ?_)
    exact (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨?_,fun x hx => div_nonneg (le_min hx.1 (unitize_range L hl).1) (hh x).le⟩
  unfold unpack
  fun_prop (disch := exact fun x _ => (hh x).ne')

theorem unpack_eq (hl : 0 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    unpack L (unitize x) = min x L := by
  have hh : min (unitize x) (unitize L) = unitize (min x L) := by
    have hu : unitize x ≤ unitize L ↔ x ≤ L := by
      rw [unitize,unitize,div_le_div_iff₀ (by positivity) (by positivity)]
      constructor <;> intro h <;> linarith
    rcases le_total x L with h|h
    · rw [min_eq_left h,min_eq_left (hu.mpr h)]
    have hl' : unitize L ≤ unitize x := by
      rw [unitize,unitize,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [min_eq_right h,min_eq_right hl']
  rw [unpack,hh,unitize]
  have hm := le_min hx hl
  have hd : 1 - min x L / (1 + min x L) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))).ne'
  field_simp
  ring

theorem tail_loss (hf : ∀ x, 0 ≤ x → |f x| ≤ K*(1+x)) (hk : 0 ≤ K) (hl : 1 ≤ L)
    {x : ℝ} (hx : 0 ≤ x) :
    |f x - f (min x (2*L))| ≤ 8*K*(x - min x L) := by
  by_cases he : x ≤ 2*L
  · rw [min_eq_left he,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left ..))
  have hs : L ≤ x := by linarith
  rw [min_eq_right (not_le.mp he).le,min_eq_right hs]
  apply (abs_sub _ _).trans
  exact (add_le_add (hf x hx) (hf (2*L) (by linarith))).trans (by nlinarith)

omit [DecidableEq κ] in
theorem obs_mono {m : Option ℕ} [Nonempty ι] (hv : Valid (Fintype.card ι) p m)
    (F : Matrix κ ι ℂ) (hh : ∀ x, 0 ≤ x → f x ≤ g x) : obs p m F f ≤ obs p m F g := by
  apply hv.mono
  intro b
  exact sum_le_sum fun i _ => hh _ ((subgram_psd F b).eigenvalues_nonneg i)

end ConvexLaw

end ManovaMoments
