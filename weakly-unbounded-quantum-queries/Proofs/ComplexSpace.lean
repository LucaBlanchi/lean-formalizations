module

public import Proofs.ComplexFolding
import Mathlib.Tactic.Positivity

/-! Move the endpoint through adjoints and conjugate the second tensor factor.
Only the final parallel states are realified. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical ComplexConjugate

variable {W D A : Type} [Fintype W] [Fintype D] {q r : ℕ} {u v : Cube A → W → ℂ}

theorem cshift_run (hu : CRun A W r u) (hv : CRun A W (q+1) v) :
    ∃ a b, CRun A W (r+q) a ∧ CRun A W 1 b ∧
      ∀ x, overlap (u x) (v x) = overlap (a x) (b x) := by
  induction q generalizing r u v with
  | zero => exact ⟨_,_,hu,hv,fun _ => rfl⟩
  | succ q ih =>
    obtain ⟨w,p,U,hw,he⟩ := ComplexRun.last hv rfl
    obtain ⟨a,b,ha,hb,h⟩ := ih ((hu.free U.reverse).query p trivial) hw
    rw [show r+(q+1) = r+1+q by omega]
    refine ⟨a,b,ha,hb,fun x => ?_⟩
    rw [← h,he,← U.rev_inner]
    exact sum_congr rfl fun i _ => by simp; ring

theorem ccontract_overlap (a : W × D → ℂ) (b : D → ℂ) (v : W → ℂ) :
    overlap a (ctensor v (conjState b)) = overlap (ccontract a b) v := by
  rw [overlap_split,overlap_split,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [ccontract_apply,map_sum,sum_mul,Complex.re_sum]
  exact sum_congr rfl fun j _ => by simp [ctensor,conjState,mul_comm,mul_left_comm]

theorem overlap_scale (a b : W → ℂ) (c : ℝ) :
    overlap ((c:ℂ) • a) b = c * overlap a b := by
  simp [overlap,mul_sum,mul_assoc,mul_add]

theorem cfold_pair (hu : CRun A W (q+1) u) (hv : CRun A W (q+1) v) :
    parallel A (q+1) (fun x => overlap (u x) (v x) / Real.sqrt (Fintype.card W)^q) := by
  have : Nonempty W := by
    by_contra! h
    have := hu.norm 0
    simp [overlap] at this
  obtain ⟨a,b,ha,hb,h⟩ := cshift_run hu hv
  rw [show q+1+q=2*q+1 by omega] at ha
  obtain ⟨T,inst,y,z,hy,hz,hc⟩ := cfold_run ha
  have ht := (cbatch_one hb).ctensor hz.conjugate
  rw [add_comm 1] at ht
  refine Mix.pure ⟨_,inferInstance,_,_,hy.realify,ht.realify,?_⟩
  funext x
  rw [split_inner,ccontract_overlap,hc,h,inv_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_inv,overlap_scale,div_eq_inv_mul]

theorem complex_transfer {n : ℕ} {p : Signal A} (h : complexDimension n A (q+1) p) :
    parallel A (q+1) (fun x => p x / Real.sqrt n^q) := by
  refine Mix.scale h _ ?_
  rintro _ ⟨W,inst,hw,u,M,hu,_,rfl⟩
  have : Nonempty W := by
    by_contra! h
    have := hu.norm 0
    simp [overlap] at this
  have hn := lt_of_lt_of_le Fintype.card_pos hw
  let c := Real.sqrt (Fintype.card W)^q
  let t := Real.sqrt n^q
  have hc : 0 < c := by unfold c;positivity
  have ht : 0 < t := by unfold t;positivity
  have hl : c/t ≤ 1 := (div_le_one ht).mpr (by unfold c t;gcongr)
  have hz := Mix.two (cfold_pair hu (hu.free M)) (batch_fair A (q+1)) (div_nonneg hc.le ht.le) hl
  convert hz using 1
  ext x
  change _ / t = c/t * (_ / c) + _
  rw [mul_zero,add_zero]
  field_simp

end WeakQueries
