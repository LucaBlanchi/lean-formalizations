module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

namespace JSJLocal

noncomputable section

open Set Metric Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def depth (x : E) : ℝ := 1 - ‖x‖^2

def height (ξ x : E) : ℝ := (1 - inner ℝ ξ x)^2

/-- Sublevel of the squared horofunction together with its ideal centre. -/
def horo (ξ : E) (ε : ℝ) : Set E := {x | x = ξ ∨ height ξ x < ε * depth x}

/-- K is taken with the cusp topology. -/
structure Cusp (K : Set E) where
  val : E
  mem : val ∈ K

def generators (K : Set E) : Set (Set (Cusp K)) :=
  {S | (∃ U : Set E, IsOpen U ∧ S = Cusp.val ⁻¹' U) ∨
     (∃ ξ : E, ‖ξ‖ = 1 ∧ ∃ ε : ℝ, 0 < ε ∧ S = Cusp.val ⁻¹' horo ξ ε)}

instance cuspTopology (K : Set E) : TopologicalSpace (Cusp K) :=
  TopologicalSpace.generateFrom (generators K)

variable {K : Set E} {ξ x b : E} {ε t : ℝ}

theorem cusp_val : Continuous (Cusp.val : Cusp K → E) := by
  refine continuous_def.mpr fun U hU => ?_
  exact TopologicalSpace.isOpen_generateFrom_of_mem (g := generators K) (.inl ⟨U,hU,rfl⟩)

theorem horo_open (hξ : ‖ξ‖ = 1) (he : 0 < ε) :
    IsOpen ((Cusp.val : Cusp K → E) ⁻¹' horo ξ ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (g := generators K) (.inr ⟨ξ,hξ,ε,he,rfl⟩)

def mix (x b : E) (t : ℝ) : E := (1-t) • x + t • b

theorem depth_mix (x b : E) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*depth x + t*depth b ≤ depth (mix x b t) := by
  have hn : ‖mix x b t‖ ≤ (1-t)*‖x‖ + t*‖b‖ := by
    unfold mix
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  have hq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  unfold depth
  linarith only [hq, mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (‖x‖-‖b‖))]

theorem height_mix (ξ x b : E) (ht : 0 ≤ t) (hu : t ≤ 1) :
    height ξ (mix x b t) ≤ 2*(1-t)*height ξ x + 2*t*t*height ξ b := by
  have he : 1 - inner ℝ ξ (mix x b t) =
      (1-t)*(1-inner ℝ ξ x) + t*(1-inner ℝ ξ b) := by
    rw [mix, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  unfold height
  rw [he]
  have hs := sq_nonneg ((1-t)*(1-inner ℝ ξ x) - t*(1-inner ℝ ξ b))
  have hl := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (1-inner ℝ ξ x))
  linarith only [hs,hl]

theorem horo_mix (hξ : ‖ξ‖ = 1) (he : 0 < ε) (hx : x ∈ horo ξ (ε/2))
    (ht : 0 ≤ t) (hu : t ≤ 1) (hs : 2*t*height ξ b < ε * depth b) :
    mix x b t ∈ horo ξ ε := by
  rcases ht.eq_or_lt with rfl|ht
  · have hm : mix x b 0 = x := by simp [mix]
    rw [hm]
    rcases hx with h|h
    · exact .inl h
    · right
      have hh : 0 ≤ height ξ x := sq_nonneg _
      linarith
  right
  have h1 : 2*height ξ x ≤ ε*depth x := by
    rcases hx with rfl|h
    · simp [height,depth,hξ]
    · linarith
  linarith only [height_mix ξ x b ht.le hu,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu),
    mul_lt_mul_of_pos_left hs ht, mul_le_mul_of_nonneg_left (depth_mix x b ht.le hu) he.le]

end
end JSJLocal
