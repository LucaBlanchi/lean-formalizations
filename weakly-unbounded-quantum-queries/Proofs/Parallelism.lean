module

public import Proofs.Interference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Classical parity sampling also provides a one-batch quantum simulation. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset Real
open scoped Classical

variable {A I : Type} [Fintype I] {q : ℕ}

theorem signed_pair (a b : Path A q) (c : Bit) :
    parallel A q (fun x => sign c*(phase a x*phase b x)) := by
  let u := fun (x : Cube A) (_ : Unit) => phase a x*sign c
  let v := fun (x : Cube A) (_ : Unit) => phase b x
  have hu : Batch A Unit q u :=
    ⟨fun _ => sign c, fun _ => a, Gate.id _,by simp [inner],fun _ => rfl⟩
  have hv : Batch A Unit q v :=
    ⟨fun _ => 1, fun _ => b, Gate.id _,by simp [inner],by intro x;ext;simp [v,Gate.id]⟩
  exact .pure ⟨Unit,inferInstance,u,v,hu,hv,by ext;simp [u,v,inner];ring⟩

theorem parallel_sample {T : ℝ} (ht : 0 < T) (w : I → ℝ) (hw : ∑ i, |w i| ≤ T)
    (a b : I → Path A q) :
    parallel A q (fun x => (∑ i, w i*(phase (a i) x*phase (b i) x))/T) := by
  let c (i : I) : Bit := if 0 ≤ w i then 0 else 1
  let u (i : I) := fun x => sign (c i)*(phase (a i) x*phase (b i) x)
  have alg (i) : parallel A q (u i) := signed_pair _ _ _
  have eq (x : Cube A) (i : I) : |w i| * u i x = w i*(phase (a i) x*phase (b i) x) := by
    unfold u c
    split
    · rename_i h;rw [abs_of_nonneg h,sign_zero,one_mul]
    rename_i h;rw [abs_of_neg (not_le.mp h),sign_one,neg_one_mul,neg_mul_neg]
  have hz : parallel A q (fun _ => 0) := Mix.fair
    (by simpa [parallel,phase,address] using parallel_parity (A:=A) (q:=q) (fun _ => none) 0)
    (by simpa [parallel,phase,address] using parallel_parity (A:=A) (q:=q) (fun _ => none) 1)
  simpa only [parallel,eq] using Mix.weighted hz ht (fun i => |w i|) hw (fun i => abs_nonneg _) u alg

variable [Fintype A] {p : Signal A}

theorem to_batch (h : adaptive A q p) :
    parallel A q (fun x => p x / ((Fintype.card A:ℝ)+1)^q) := by
  refine Mix.scale h _ ?_
  rintro _ ⟨W,inst,u,v,hu,hv,rfl⟩
  obtain ⟨a,ha⟩ := expand_run hu
  obtain ⟨b,hb⟩ := expand_run hv
  let c (ij : Path A q × Path A q) := inner (a ij.1) (b ij.2)
  have e (x) : inner (u x) (v x) = ∑ ij, c ij*(phase ij.1 x*phase ij.2 x) := by
    rw [ha.expr,inner_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_comm,hb.expr,inner_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change phase i x*(phase j x * inner (b j) (a i)) =
      inner (a i) (b j)*(phase i x*phase j x)
    rw [inner_comm];ring
  simp only [e]
  refine parallel_sample (by positivity) c ?_ Prod.fst Prod.snd
  rw [Fintype.sum_prod_type]
  have h₃ := mul_le_mul (total_length ha.norm) (total_length hb.norm) (by positivity) (by positivity)
  rw [Real.mul_self_sqrt (by positivity),path_card,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h₃
  refine le_trans ?_ h₃
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => inner_cs _ _

theorem batch_upper (f : Cube A → Bit) :
    cost (parallel A) f ≤ (1+logb 2 ((Fintype.card A:ℝ)+1))*cost (adaptive A) f := by
  let t := (Fintype.card A:ℝ)+1
  have ht : 1 ≤ t := by simp [t]
  have hc : 0 ≤ logb 2 t := logb_nonneg (by norm_num) ht
  change _ ≤ (1+logb 2 t)*_
  rw [mul_comm,← div_le_iff₀ (by linarith : 0 < 1+logb 2 t)]
  apply lower_cost (adaptive_admits _)
  intro q b hb
  rw [div_le_iff₀ (by linarith)]
  have he : feasible (parallel A) f q (b/t^q) := by
    obtain ⟨h,hh,p,hp,hx⟩ := hb
    have pos : 0 < t^q := by unfold t;positivity
    refine ⟨div_pos h pos,(div_le_self h.le (one_le_pow₀ ht)).trans hh,_,to_batch hp,?_⟩
    intro x
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hx x) pos.le
  refine he.upper.trans ?_
  unfold budget
  rw [show 1/(b/t^q) = 1/b * t^q by rw [div_div_eq_mul_div];ring,
    logb_mul (one_div_ne_zero hb.1.ne') (by unfold t;positivity),logb_pow]
  nlinarith only [hb.penalty,hc]

end WeakQueries
