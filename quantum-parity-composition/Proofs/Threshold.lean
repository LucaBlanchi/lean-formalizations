module

public import Proofs.Bounds
import Mathlib.Tactic.Linarith

/-! Synthesis of a strict sign polynomial by controlled characters. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A : Type} [Fintype W] [Fintype A] {q r : ℕ}

theorem char_circuit (a : Fin q → A) :
    ∃ U, Circuit A Unit q U ∧ ∀ x, U x 1 () = character a x := by
  induction q with
  | zero => exact ⟨_,.start,fun x => by simp [character]⟩
  | succ q ih =>
    obtain ⟨U,hU,hu⟩ := ih (fun i => a i.succ)
    refine ⟨_,hU.query (Oracle.single (a 0) fun _ => true),fun x => ?_⟩
    rw [single_step,hu]
    simp [character,Fin.prod_univ_succ]

theorem low_circuit {u : Vec (Cube A)} (hu : u ∈ low A (q+1)) :
    ∃ (I : Type) (_ : Fintype I) (U : CircuitFn A I) (a b : Vec I),
      Circuit A I q U ∧ ∀ x, inner b (U x a) = u x := by
  obtain ⟨f,t,ht,_,he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hu
  have one (i : ↥t) : ∃ U, Circuit A Unit q U ∧ ∀ x, U x 1 () = i.val x := by
    obtain ⟨n,hn,a,ha⟩ := ht i.property
    obtain ⟨U,hU,hu⟩ := char_circuit a
    exact ⟨U,hU.pad (by omega),fun x => by rw [ha,hu]⟩
  choose U hU h using one
  refine ⟨↥t × Unit,inferInstance,_,1,fun i => f i.1.val,bundled U hU,fun x => ?_⟩
  rw [← he,inner,Fintype.sum_prod_type,Finset.sum_apply]
  refine Eq.trans ?_ (sum_coe_sort t (fun i => (f i • i) x))
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg (f i.val * ·) (h i x)

def factor (u : Vec W) := (√(inner u u))⁻¹

theorem normalize {u : Vec W} (h : u ≠ 0) :
    0 < factor u ∧ inner (factor u • u) (factor u • u) = 1 := by
  have hp := lt_of_le_of_ne (pos u) (fun e => h (definite e.symm))
  unfold factor
  exact ⟨inv_pos.mpr (Real.sqrt_pos.mpr hp),by
    rw [scale_left,scale_right,← mul_assoc,← mul_inv,Real.mul_self_sqrt hp.le,inv_mul_cancel₀ hp.ne']⟩

theorem strict_ampl (f : Cube A → Bool) {u : Vec (Cube A)}
    (hu : u ∈ low A (q+1)) (hs : strict f u) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1/2 ∧ amplitude f ε q := by
  obtain ⟨I,hi,U,a,b,hU,he⟩ := low_circuit hu
  have hp (x : Cube A) : 0 < sign (f x)*inner b (U x a) := by rw [he];exact hs x
  let z : Cube A := fun _ => false
  have ha : a ≠ 0 := by
    intro h
    obtain ⟨G,hG⟩ := hU.gate z
    specialize hp z
    simp [h,hG] at hp
  have hb : b ≠ 0 := by
    intro h
    specialize hp z
    simp [h] at hp
  obtain ⟨fa,ea⟩ := normalize ha
  obtain ⟨fb,eb⟩ := normalize hb
  let v (x : Cube A) := sign (f x)*inner (factor b • b) (U x (factor a • a))
  have hv (x : Cube A) : 0 < v x := by
    obtain ⟨G,hG⟩ := hU.gate x
    unfold v
    rw [hG,map_smul,scale_left,scale_right,mul_left_comm,mul_left_comm (sign _),← hG]
    exact mul_pos fb (mul_pos fa (hp x))
  obtain ⟨y,_,hy⟩ := exists_min_image univ v ⟨z,mem_univ _⟩
  refine ⟨(1-min 1 (v y))/2,by linarith [min_le_left (1:ℝ) (v y)],
    by linarith [lt_min (show (0:ℝ) < 1 by norm_num) (hv y)],I,hi,U,_,_,hU,ea,eb,fun x => ?_⟩
  change _ ≤ v x
  linarith [min_le_right (1:ℝ) (v y),hy x (mem_univ _)]

theorem td_attained (f : Cube A → Bool) : ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1/2 ∧ L f ε = td f := by
  have h : ∃ u ∈ low A (td f+1), strict f u :=
    Nat.sInf_mem (s:={n | ∃ u ∈ low A (n+1), strict f u})
      ⟨_,witness (ampl_L f (le_refl 0)) (by norm_num)⟩
  obtain ⟨u,hu,hs⟩ := h
  obtain ⟨ε,hε,he,ha⟩ := strict_ampl f hu hs
  exact ⟨ε,hε,he,le_antisymm ((ampl_iff hε).mp ha) (td_lower f hε he)⟩

end ParityComposition
