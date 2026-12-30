module

public import Proofs.GaugeExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite real second-difference argument. The central value of a good
transition cannot remain near one if both perturbed trajectories are small. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend.Witness
open Finset Layers Filter Topology
open scoped Classical
variable {X A : Type} [Fintype X] [Nonempty X] {enc : X → Cube A} {F : Vec X}
    {D C P Q M a e s : ℝ} {k t : ℕ} (W : Witness enc F D)

theorem comparison (hC : 1 ≤ C) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (he : 0 ≤ e) (h₁ : a*e^2=M*s^2)
    (hp : 0 ≤ 1-D*s/2-M*W.gainFactor*s^3)
    (hp' : 0 ≤ 1-D*e/2)
    (hpos : ∀ i u,norm2 (W.gauge M s (W.step i s u (M • u))) ≤ rate C s * norm2 (W.gauge M s u))
    (hneg : ∀ z : ℝ,∀ i u,norm2 (query enc i (u+z • W.M i u)) ≤ (1+P*z^2)*norm2 u)
    (hfull : ∀ i,∀ u : Triple X,(∑ j,norm2 (W.gauge 0 e (W.step i e (u j) (mix a u j)))) ≤
      rate Q e * ∑ j,norm2 (W.gauge 0 e (u j)))
    {f : Word X k → ℝ} (hf : Transition enc k t f) :
    2*mean F f ≤ Real.exp (t*(s+C*s^3)-k*(D*s+M*W.gainFactor*s^3)) +
      Real.exp (t*(P*(a*e^2)^2)) + 2*a^2*Real.exp (t*(e+Q*e^3)-k*(D*e)) := by
  obtain ⟨u,hu,ht⟩ := W.amplitude a e hf
  have hplus : |mean F (readPort (row a) u)| ≤
      Real.exp (t*(s+C*s^3)-k*(D*s+M*W.gainFactor*s^3)) := by
    refine W.estimate hs hC hM hp (row_energy _ _ (ht Unit _ _ _ (rate_ge hC hs) ?_))
    intro i
    refine W.call_contract a e i rfl h₁ (fun v => ?_)
    have hh := hpos i v
    rw [step,map_smul,←mul_smul,mul_comm (s^2) M] at hh
    exact hh
  have hminus : |mean F (readPort (row (-a)) u)| ≤ Real.exp (t*(P*(a*e^2)^2)) := by
    let r := 1+P*((-a)*e^2)^2
    have hr : 1 ≤ r := by unfold r;linarith [mul_nonneg (show 0 ≤ P by linarith) (sq_nonneg ((-a)*e^2))]
    have h₁ : self (LinearMap.id : End X) := fun _ _ => rfl
    have hu := row_energy (-a) u (ht Unit _ LinearMap.id _ hr
      (fun i => W.call_contract a e i (neg_sq _) rfl (hneg _ i)))
    have hh := Bend.estimate (a:=P*((-a)*e^2)^2) (b:=0) W.hf h₁
      (by simp : (LinearMap.id : End X) 1 = (1:ℝ) • (1:Vec X))
      (by simp : (LinearMap.id : End X) F = (1:ℝ) • F)
      hu zero_le_one one_pos (by linarith) (plain_estimate hP _) (by simp)
    simpa [neg_mul] using hh
  have h₂ : |mean F (u 2)| ≤ Real.exp (t*(e+Q*e^3)-k*(D*e)) := by
    have hh := all_energy u (ht Port basisVec (W.gauge 0 e) _ (rate_ge hQ he)
      (fun i => W.full_contract a e i (hfull i)))
    simpa using W.estimate he hQ (le_refl 0) (by simpa using hp') hh
  rw [← hu]
  linarith only [mean_row (F:=F) u a,(le_abs_self _).trans hplus,(le_abs_self _).trans hminus,
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h₂) (sq_nonneg a)]

theorem asymptotic_comparison [Fintype A] :
    ∃ C P Q : ℝ,1 ≤ C ∧ 1 ≤ P ∧ 1 ≤ Q ∧ ∀ M β : ℝ,0 < M → 0 < β → M*β^2 ≤ 1 →
      ∀ᶠ e in 𝓝[>] (0:ℝ),∀ k t : ℕ,∀ f : Word X k → ℝ,Transition enc k t f →
      2*mean F f ≤ Real.exp (t*(β*e+C*(β*e)^3)-k*(D*(β*e)+M*W.gainFactor*(β*e)^3)) +
        Real.exp (t*(P*(M*β^2*e^2)^2)) +
        2*(M*β^2)^2*Real.exp (t*(e+Q*e^3)-k*(D*e)) := by
  obtain ⟨C,hC,hc⟩ := W.scalar
  obtain ⟨P,hP,hp⟩ := W.plain
  obtain ⟨Q,hQ,hq⟩ := W.triple
  refine ⟨C,P,Q,hC,hP,hQ,fun M β hM hβ h => ?_⟩
  have ht : Tendsto (fun e => β*e) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hcont : Continuous (fun e => β * e) := by fun_prop
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)
    filter_upwards [self_mem_nhdsWithin] with e he
    exact mul_pos hβ he
  have hu : ∀ᶠ e in 𝓝[>] (0:ℝ),0 ≤ 1-D*(β*e)/2-M*W.gainFactor*(β*e)^3 := by
    have hh : Continuous (fun e => 1-D*(β*e)/2-M*W.gainFactor*(β*e)^3) := by fun_prop
    exact (hh.continuousWithinAt.eventually (le_mem_nhds (by norm_num)))
  have hv : ∀ᶠ e in 𝓝[>] (0:ℝ),0 ≤ 1-D*e/2 := by
    have hh : Continuous (fun e => 1-D*e/2) := by fun_prop
    exact (hh.continuousWithinAt.eventually (le_mem_nhds (by norm_num)))
  filter_upwards [hu,hv,ht.eventually (hc M hM.le),hq,self_mem_nhdsWithin] with e h₁ h₂ h₃ h₄ he
  have he' : 0 < e := he
  exact fun _ _ _ hf => W.comparison hC hP hQ hM.le (by positivity) he'.le (by ring)
    h₁ h₂ h₃ hp (fun i => h₄ i _ (by positivity) h) hf

end DirectProduct.Bend.Witness
