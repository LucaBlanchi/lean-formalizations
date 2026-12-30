module

public import Proofs.GaugePorts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform real interpolation bound for a single call, for all step sizes
between zero and the square of the gauge parameter. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend.Witness
open Finset Layers Filter Topology
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F : Vec X} {D : ℝ}
    (W : Witness enc F D)

theorem port_extend {i : A} {a C s : ℝ}
    (h : ∀ u,(∑ j,norm2 (u j)) = 1 → 0 ≤ W.portsGap i a C s u) (u : Triple X) :
    (∑ j,norm2 (W.gauge 0 s (W.step i s (u j) (mix a u j)))) ≤
      rate C s * ∑ j,norm2 (W.gauge 0 s (u j)) := by
  let f (v : Vec (Port × X)) := W.portsGap i a C s (Function.curry v)
  have he : 0 ≤ f (Function.uncurry u) := by
    refine normalized f ?_ ?_ ?_ _
    · have h₀ (j) : mix a (0:Triple X) j = 0 := by simp [mix]
      change W.portsGap i a C s 0 = 0
      simp [portsGap,gap,h₀,step,norm2]
    · intro c v
      change W.portsGap i a C s (c • Function.curry v) = _
      simp only [f,portsGap,Pi.smul_apply,mix_scale,W.gap_smul,mul_sum]
    intro v hv
    rw [norm2,dot,Fintype.sum_prod_type] at hv
    exact h _ hv
  change 0 ≤ W.portsGap i a C s u at he
  simp only [portsGap,gap,sum_sub_distrib,←mul_sum,sub_nonneg] at he
  exact he

theorem triple [Fintype A] :
    ∃ C : ℝ,1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),∀ i a,0 ≤ a → a ≤ 1 → ∀ u : Triple X,
      (∑ j,norm2 (W.gauge 0 s (W.step i s (u j) (mix a u j)))) ≤
      rate C s * ∑ j,norm2 (W.gauge 0 s (u j)) := by
  let K := Set.Icc (0:ℝ) 1 ×ˢ {u : Triple X | (∑ j,norm2 (u j))=1}
  have hk : IsCompact K := isCompact_Icc.prod (compact_triple X)
  let f (i : A) (y : ℝ × Triple X) := W.portsRest i y.1 0 0 y.2
  have hc (i) : Continuous (f i) := by unfold f portsRest;fun_prop
  obtain ⟨C,hC,hf⟩ := Bend.finite_bound hk f hc
  refine ⟨C,hC,?_⟩
  rw [eventually_all]
  intro i
  let p (s : ℝ) (y : ℝ × Triple X) := W.portsLead i y.1 s y.2
  let r (s : ℝ) (y : ℝ × Triple X) := W.portsRest i y.1 C s y.2
  have he : ∀ᶠ s in 𝓝 (0:ℝ),∀ y ∈ K,0 ≤ p s y+s^2*r s y := by
    refine cubic_uniform hk (p:=p) (r:=r)
      (by unfold p portsLead;fun_prop) (by unfold r portsRest;fun_prop)
      (fun _ _ => sum_nonneg fun _ _ => W.lead_nonneg _ _ _ _) ?_
    intro y hy _
    have hh : (∑ j,norm2 (y.2 j)) = 1 := hy.2
    rw [show r 0 y = W.portsRest i y.1 C 0 y.2 from rfl,W.port_zero,hh,mul_one]
    change 0 < f i y + C
    linarith [neg_le_abs (f i y),hf i y hy]
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  intro a ha ha'
  apply W.port_extend
  intro u hu
  rw [port_identity]
  exact mul_nonneg (le_of_lt hs) (h (a,u) ⟨⟨ha,ha'⟩,hu⟩)

end DirectProduct.Bend.Witness
