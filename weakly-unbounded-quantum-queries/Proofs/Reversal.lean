module

public import Proofs.Folding
public import Proofs.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving q−1 queries through the scalar product leaves an odd chain
and one endpoint. Folding this chain proves the space simulation. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {W D A : Type} [Fintype W] [Fintype D] {q r : ℕ} {u v : Cube A → W → ℝ}

theorem shift_run (hu : Run A W r u) (hv : Run A W (q+1) v) :
    ∃ a b, Run A W (r+q) a ∧ Run A W 1 b ∧
      ∀ x, inner (u x) (v x) = inner (a x) (b x) := by
  induction q generalizing r u v with
  | zero => exact ⟨_,_,hu,hv,fun _ => rfl⟩
  | succ q ih =>
    obtain ⟨w,p,U,hw,he⟩ := hv.last rfl
    obtain ⟨a,b,ha,hb,h⟩ := ih ((hu.free U.reverse).query p) hw
    rw [show r+(q+1) = r+1+q by omega]
    refine ⟨a,b,ha,hb,fun x => ?_⟩
    rw [← h,he,← U.rev_inner]
    exact sum_congr rfl fun i _ => by dsimp only;ring

theorem contract_inner (a : W × D → ℝ) (b : D → ℝ) (v : W → ℝ) :
    inner a (tensor v b) = inner (contract a b) v := by
  unfold inner
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [contract_apply,sum_mul]
  exact sum_congr rfl fun j _ => by unfold tensor;ring

theorem fold_pair (hu : Run A W (q+1) u) (hv : Run A W (q+1) v) :
    parallel A (q+1) (fun x => inner (u x) (v x) / Real.sqrt (Fintype.card W)^q) := by
  have : Nonempty W := by
    by_contra! h
    have := hu.norm 0
    simp [inner] at this
  obtain ⟨a,b,ha,hb,h⟩ := shift_run hu hv
  rw [show q+1+q=2*q+1 by omega] at ha
  obtain ⟨T,inst,y,z,hy,hz,hc⟩ := fold_run ha
  have ht := (batch_one hb).tensor hz
  rw [add_comm 1] at ht
  refine Mix.pure ⟨_,inferInstance,_,_,hy,ht,?_⟩
  ext x
  rw [contract_inner,hc,h,inv_pow]
  simp [inner,mul_assoc,← mul_sum,div_eq_inv_mul]

theorem batch_fair (A : Type) (q : ℕ) : parallel A q (fun _ => 0) := Mix.fair
  (by simpa [parallel,phase,address] using parallel_parity (A:=A) (q:=q) (fun _ => none) 0)
  (by simpa [parallel,phase,address] using parallel_parity (A:=A) (q:=q) (fun _ => none) 1)

theorem space_transfer {n : ℕ} {p : Signal A} (h : dimension n A (q+1) p) :
    parallel A (q+1) (fun x => p x / Real.sqrt n^q) := by
  refine Mix.scale h _ ?_
  rintro _ ⟨W,inst,u,M,hw,hu,_,rfl⟩
  have : Nonempty W := by
    by_contra! h
    have := hu.norm 0
    simp [inner] at this
  have hn := lt_of_lt_of_le Fintype.card_pos hw
  let c := Real.sqrt (Fintype.card W)^q
  let t := Real.sqrt n^q
  have hc : 0 < c := by unfold c;positivity
  have ht : 0 < t := by unfold t;positivity
  have hl : c/t ≤ 1 := (div_le_one ht).mpr (by unfold c t;gcongr)
  have hz := Mix.two (fold_pair hu (hu.free M)) (batch_fair A (q+1)) (div_nonneg hc.le ht.le) hl
  convert hz using 1
  ext x
  change _ / t = c/t * (_ / c) + _
  rw [mul_zero,add_zero]
  field_simp

end WeakQueries
