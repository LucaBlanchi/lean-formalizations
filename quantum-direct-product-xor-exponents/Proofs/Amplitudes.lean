module

public import Proofs.Interference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A transition against a single fixed terminal vector attains the full
Euclidean norm of the signed mean, even with discarded branches. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X A I : Type} [Fintype X] [Fintype I] {n t : ℕ} {enc : X → Cube A} {τ : Vec X}
    {f : Word X n → ℝ} {z : ℝ} {P : MetricForm X}

theorem dot_moment (τ : Vec X) (v : X → Vec I) (b : Vec I) :
    dot b (moment τ v) = dot τ (fun x => dot b (v x)) := by
  simp only [dot,moment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem normalized {b : Vec I} (h : b ≠ 0) :
    ∃ c : Vec I,dot c c = 1 ∧ dot c b ^ 2 = dot b b := by
  have hp := dot_pos b h
  let t := Real.sqrt (dot b b)
  have ht : 0 < t := Real.sqrt_pos.mpr hp
  have he : t^2 = dot b b := Real.sq_sqrt hp.le
  refine ⟨t⁻¹ • b,?_,?_⟩
  · rw [dot_scale,dot_comm,dot_scale,← he,sq,← mul_assoc t⁻¹ t t,inv_mul_cancel₀ ht.ne',
      one_mul,inv_mul_cancel₀ ht.ne']
  rw [dot_scale,← he,sq t,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul,sq]

theorem Reach.transition {u : Word X n → Vec I} (h : Reach (codes enc n) t u) (τ : Vec X) :
    ∃ f,Transition enc n t f ∧ (payoff τ f)^2 = coherent (masses τ n) (gram u) := by
  rw [moment_sq]
  by_cases he : moment (masses τ n) u = 0
  · exact ⟨_,zero_transition enc n t,by simp [he,payoff,dot]⟩
  obtain ⟨c,hc,he⟩ := normalized he
  obtain ⟨D,_,v,hv,hh⟩ := h.realize
  let a := Sum.elim (0 : Vec D) c
  refine ⟨fun x => dot c (u x),⟨D ⊕ I,inferInstance,v,a,hv,?_,?_⟩,?_⟩
  · rw [show dot a a = _ from dot_join _ _ _ _,hc];simp [dot]
  · intro x
    change dot c (u x) = dot a (v (codes enc n x))
    simp [dot,a,Fintype.sum_sum_type,hh]
  rw [dot_moment] at he
  exact he

theorem Transition.upper [Nonempty X] (h : Transition enc n t f) (hz : z^2 ≤ 1)
    (hP : cohValid enc τ z P) :
    (z^2)^t * (payoff τ f)^2 ≤ (P 1)^n := by
  obtain ⟨I,_,u,c,hu,hc,e⟩ := h
  obtain ⟨p,hp⟩ := law_exists X
  obtain ⟨Q,hQ,hq⟩ := coh_iterate hP p hp n
  let v (x : Word X n) := u (codes enc n x)
  have he : payoff τ f = dot c (moment (masses τ n) v) := by
    rw [dot_moment];unfold payoff;exact sum_congr rfl fun x _ => by rw [e];rfl
  have hh := dot_bound c (moment (masses τ n) v)
  rw [hc,one_mul,← moment_sq,← he] at hh
  have he' := positive_psd hQ.psd (gram_psd v)
  rw [LinearMap.sub_apply] at he'
  rw [← hq]
  exact (mul_le_mul_of_nonneg_left (hh.trans (sub_nonneg.mp he')) (by positivity)).trans
    (pure_price (hQ.empty _) (masses_law hp n) hz hu)

theorem Transition.bound [Nonempty X] (h : Transition enc n t f) (hz : z^2 ≤ 1) (τ : Vec X) :
    (z^2)^t * (payoff τ f)^2 ≤ (cohValue enc τ z)^n := by
  let S := {c | ∃ P,cohValid enc τ z P ∧ c = P 1}
  have hs : S.Nonempty := ⟨_,_,coh_diag enc τ hz,rfl⟩
  have hp : ∀ᶠ u in 𝓝[>] (sInf S), (z^2)^t * (payoff τ f)^2 ≤ u^n := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    obtain ⟨_,⟨Q,hQ,rfl⟩,hL⟩ := exists_lt_of_csInf_lt hs hb
    exact (h.upper hz hQ).trans (pow_le_pow_left₀ hQ.unit_pos hL.le n)
  exact ge_of_tendsto ((continuousWithinAt_id (x:=sInf S) (s:=Set.Ioi _)).pow n).tendsto hp

end DirectProduct
