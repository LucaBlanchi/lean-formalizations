module

public import Proofs.GaugeCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local energy bounds on the positive and negative real axes. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers Filter Topology
open scoped Classical
variable {X A Y : Type} [Fintype X] [Fintype A] [TopologicalSpace Y]
    {enc : X → Cube A} {F : Vec X} {D : ℝ}

theorem finite_bound {K : Set Y} (hK : IsCompact K) (f : A → Y → ℝ)
    (hf : ∀ i,Continuous (f i)) :
    ∃ C : ℝ,1 ≤ C ∧ ∀ i y,y ∈ K → |f i y| < C := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (f:=fun y => ∑ i,|f i y|) (by fun_prop)
  refine ⟨|B|+1,by linarith [abs_nonneg B],fun i y hy => ?_⟩
  have he := hB y hy
  rw [Real.norm_eq_abs] at he
  have hh := single_le_sum (f:=fun i => |f i y|) (fun _ _ => abs_nonneg _) (mem_univ i)
  linarith [le_abs_self (∑ i,|f i y|),le_abs_self B]

namespace Witness
variable (W : Witness enc F D)

def half (i : A) (u : Vec X) := (1/2:ℝ) • W.tilt i u

omit [Fintype A] in
theorem scalar_identity (i : A) (a C s : ℝ) (u : Vec X) :
    W.gap i a C s u (a • u) = s*(W.lead i s u (W.half i u) +
      s^2*W.rest i a C s u (a • u) (W.half i u)) := by
  rw [W.complete i a C s u (a • u) (W.half i u),lead,half,scale_right,map_smul,dot_scale,W.skew]
  ring

theorem scalar :
    ∃ C : ℝ,1 ≤ C ∧ ∀ a : ℝ,0 ≤ a → ∀ᶠ s in 𝓝[>] (0:ℝ),∀ i u,
      norm2 (W.gauge a s (W.step i s u (a • u))) ≤ rate C s * norm2 (W.gauge a s u) := by
  let f (i : A) (u : Vec X) := W.rest i 0 0 0 u 0 (W.half i u)
  have hc (i) : Continuous (f i) := by unfold f half;fun_prop
  obtain ⟨C,hC,hf⟩ := finite_bound (compact_unit X) f hc
  refine ⟨C,hC,fun a ha => ?_⟩
  rw [eventually_all]
  intro i
  let p (s : ℝ) (u : Vec X) := W.lead i s u (W.half i u)
  let r (s : ℝ) (u : Vec X) := W.rest i a C s u (a • u) (W.half i u)
  have he : ∀ᶠ s in 𝓝 (0:ℝ),∀ u ∈ {u : Vec X | norm2 u=1},0 ≤ p s u+s^2*r s u := by
    refine cubic_uniform (compact_unit X) (p:=p) (r:=r)
      (by unfold p half;fun_prop) (by unfold r half;fun_prop) (fun _ _ => W.lead_nonneg _ _ _ _) ?_
    intro u hu h
    change norm2 u = 1 at hu
    simp only [p,lead,zero_smul,add_zero] at h
    refine lt_of_lt_of_le ?_ (W.rest_gain i a C ha h (W.half i u))
    rw [hu,mul_one]
    change 0 < f i u + C
    linarith [neg_le_abs (f i u),hf i u hu]
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  intro u
  apply sub_nonneg.mp
  apply normalized (fun u => W.gap i a C s u (a • u)) _ _ _ u
  · simp [gap,step,norm2]
  · intro c v;rw [smul_comm a c,W.gap_smul]
  · intro v hv
    rw [W.scalar_identity]
    exact mul_nonneg (le_of_lt hs) (h v hv)

theorem plain :
    ∃ C : ℝ,1 ≤ C ∧ ∀ t : ℝ,∀ i u,
      norm2 (query enc i (u+t • W.M i u)) ≤ (1+C*t^2)*norm2 u := by
  let f (i : A) (u : Vec X) := norm2 (W.M i u)
  have hc (i) : Continuous (f i) := by
    have := (W.M i).continuous_of_finiteDimensional
    unfold f;fun_prop
  obtain ⟨C,hC,hf⟩ := finite_bound (compact_unit X) f hc
  refine ⟨C,hC,fun t i u => ?_⟩
  have hm : norm2 (W.M i u) ≤ C*norm2 u := by
    apply sub_nonneg.mp
    refine normalized (fun v => C*norm2 v - norm2 (W.M i v)) (by simp [norm2]) ?_ ?_ u
    · intro a v;rw [map_smul,norm2_scale,norm2_scale];ring
    intro v hv
    rw [hv,mul_one]
    exact sub_nonneg.mpr ((le_abs_self _).trans (hf i v hv).le)
  rw [show norm2 (query enc i (u+t • W.M i u)) = norm2 (u+t • W.M i u) from query_dot _ _ _ _,
    norm2_expansion,dot_comm,W.skew]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]

end Witness
end DirectProduct.Bend
