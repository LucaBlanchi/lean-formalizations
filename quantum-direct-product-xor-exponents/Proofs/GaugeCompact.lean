module

public import Proofs.GaugeGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness makes the cubic estimates uniform in the direction.
All estimates use real finite-dimensional spaces. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers Filter Topology
open scoped Classical
variable {X A I Y : Type} [Fintype X] [Fintype I] [TopologicalSpace Y]
    {enc : X → Cube A} {F : Vec X} {D : ℝ}

theorem compact_eventually {K : Set Y} (hK : IsCompact K) {U : Set (ℝ × Y)}
    (hU : IsOpen U) (h : ∀ y ∈ K,((0:ℝ),y) ∈ U) :
    ∀ᶠ s in 𝓝 (0:ℝ),∀ y ∈ K,(s,y) ∈ U := by
  have he : U ∈ 𝓝 (0:ℝ) ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall (by
    intro y hy;rw [←nhds_prod_eq];exact hU.mem_nhds (h y hy))
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp he
  filter_upwards [hs] with a ha
  exact fun y hy => hst ⟨ha,show y ∈ t from subset_of_mem_nhdsSet ht hy⟩

theorem cubic_uniform {K : Set Y} (hK : IsCompact K) {p r : ℝ → Y → ℝ}
    (hp : Continuous (fun t : ℝ × Y => p t.1 t.2))
    (hr : Continuous (fun t : ℝ × Y => r t.1 t.2))
    (hn : ∀ s y,0 ≤ p s y) (hk : ∀ y ∈ K,p 0 y = 0 → 0 < r 0 y) :
    ∀ᶠ s in 𝓝 (0:ℝ),∀ y ∈ K,0 ≤ p s y + s^2*r s y := by
  let U := {t : ℝ × Y | 0 < p t.1 t.2 + t.1^2 * r t.1 t.2} ∪ {t : ℝ × Y | 0 < r t.1 t.2}
  have hu : IsOpen U := (isOpen_lt continuous_const
    (hp.add ((continuous_fst.pow 2).mul hr))).union (isOpen_lt continuous_const hr)
  have he (y) (hy : y ∈ K) : ((0:ℝ),y) ∈ U := by
    rcases (hn 0 y).eq_or_lt with h|h
    · exact Or.inr (hk y hy h.symm)
    exact Or.inl (by simpa using h)
  filter_upwards [compact_eventually hK hu he] with s hs
  intro y hy
  rcases hs y hy with h|h
  · exact LT.lt.le h
  exact add_nonneg (hn s y) (mul_nonneg (sq_nonneg _) (LT.lt.le h))

theorem compact_unit (X : Type) [Fintype X] :
    IsCompact {u : Vec X | norm2 u = 1} := by
  have h : IsClosed {u : Vec X | norm2 u = 1} :=
    isClosed_eq (continuous_norm2 continuous_id) continuous_const
  refine (isCompact_Icc (a:=-(1:Vec X)) (b:=1)).of_isClosed_subset h ?_
  intro u hu
  have he (x : X) : |u x| ≤ 1 := by
    have hh : u x * u x ≤ norm2 u :=
      single_le_sum (f:=fun i => u i*u i) (fun _ _ => mul_self_nonneg _) (mem_univ x)
    change norm2 u = 1 at hu
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  exact ⟨fun x => (abs_le.mp (he x)).1,fun x => (abs_le.mp (he x)).2⟩

theorem normalized (f : Vec X → ℝ) (hz : f 0 = 0)
    (hs : ∀ a u,f (a • u) = a^2*f u) (hh : ∀ u,norm2 u = 1 → 0 ≤ f u) (u) : 0 ≤ f u := by
  by_cases hu : u=0
  · rw [hu,hz]
  have hp : 0 < norm2 u := dot_pos _ hu
  let c := (Real.sqrt (norm2 u))⁻¹
  have hc : 0 < c := by unfold c;positivity
  have h : norm2 (c • u) = 1 := by
    rw [norm2_scale,show c^2 = (norm2 u)⁻¹ by unfold c;rw [inv_pow,Real.sq_sqrt hp.le],
      inv_mul_cancel₀ hp.ne']
  have he := hh _ h
  rw [hs] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

namespace Witness
variable (W : Witness enc F D) (i : A) (a C s : ℝ)

def lead (u z : Vec X) := dot (W.R i (u+s • z)) (u+s • z)

theorem lead_nonneg (u z : Vec X) : 0 ≤ W.lead i s u z := W.nonneg _ _

theorem gap_smul (c : ℝ) (u v : Vec X) :
    W.gap i a C s (c • u) (c • v) = c^2 * W.gap i a C s u v := by
  have he : W.step i s (c • u) (c • v) = c • W.step i s u v := by
    simp only [step,map_smul,smul_comm (s^2) c,←smul_add]
  rw [gap,gap,he,map_smul,map_smul,norm2_scale,norm2_scale];ring

@[fun_prop] theorem continuous_lead {u z : Y → Vec X} {s : Y → ℝ}
    (hs : Continuous s) (hu : Continuous u) (hz : Continuous z) :
    Continuous (fun y => W.lead i (s y) (u y) (z y)) := by
  have h := (W.R i).continuous_of_finiteDimensional
  unfold lead;fun_prop

@[fun_prop] theorem continuous_tilt {u : Y → Vec X} (hu : Continuous u) :
    Continuous (fun y => W.tilt i (u y)) := by
  have h := W.H.continuous_of_finiteDimensional
  have hq := (query enc i).continuous_of_finiteDimensional
  unfold tilt;fun_prop

@[fun_prop] theorem continuous_rest {u v z : Y → Vec X} {s : Y → ℝ}
    (hs : Continuous s) (hu : Continuous u) (hv : Continuous v) (hz : Continuous z) :
    Continuous (fun y => W.rest i a C (s y) (u y) (v y) (z y)) := by
  have h := W.H.continuous_of_finiteDimensional
  have hq := (query enc i).continuous_of_finiteDimensional
  have h₁ := W.lin.continuous_of_finiteDimensional
  have h₂ := W.quad.continuous_of_finiteDimensional
  have h₃ := (W.corr a).continuous_of_finiteDimensional
  have h₄ := (W.M i).continuous_of_finiteDimensional
  have h₅ := (W.R i).continuous_of_finiteDimensional
  simp only [rest,residual,cin,first,second,tail,cubic,gauge_eq]
  fun_prop

end Witness
end DirectProduct.Bend
