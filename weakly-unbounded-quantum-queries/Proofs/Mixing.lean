module

public import Proofs.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convex mixtures and classical simulation by sampling signed parities. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A I : Type} [Fintype I] {q r : ℕ} {P P' : Model A} {p v : Signal A}

theorem Mix.map (h : Mix P q p) (e : ∀ u, P q u → Mix P' r u) :
    Mix P' r p := by
  induction h with
  | pure hp => exact e _ hp
  | average w hw he u _ ih => exact .average w hw he u ih

theorem Mix.scale (h : Mix P q p) (T : ℝ)
    (e : ∀ u, P q u → Mix P' r (fun x => u x / T)) :
    Mix P' r (fun x => p x / T) := by
  induction h with
  | pure hp => exact e _ hp
  | average w hw he u _ ih =>
    simp only [sum_div,mul_div_assoc]
    exact .average w hw he (fun i x => u i x/T) ih

theorem Mix.two (h : Mix P q p) (h' : Mix P q v) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Mix P q (fun x => t*p x+(1-t)*v x) := by
  let w (a : Bool) := if a then t else 1-t
  let u (a : Bool) := if a then p else v
  have pos (a : Bool) : 0 ≤ w a := by cases a <;> simp [w,ht,hu]
  have alg (a : Bool) : Mix P q (u a) := by cases a;exact h';exact h
  simpa [w,u] using Mix.average w pos (by simp [w]) u alg

theorem Mix.fair (h : Mix P q (fun _ => 1)) (h' : Mix P q (fun _ => -1)) :
    Mix P q (fun _ => 0) := by
  simpa only [show (1:ℝ)/2*1+(1-1/2)*(-1) = 0 by norm_num] using h.two h' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem Mix.uniform [Nonempty I] (u : I → Signal A) (h : ∀ i, Mix P q (u i)) :
    Mix P q (fun x => (∑ i, u i x)/(Fintype.card I:ℝ)) := by
  have hp : (0:ℝ) < Fintype.card I := by positivity
  have t := Mix.average (fun _ : I => (Fintype.card I:ℝ)⁻¹) (fun _ => by positivity)
    (by simp [hp.ne']) u h
  simpa only [← mul_sum,div_eq_inv_mul] using t

theorem Mix.weighted (hz : Mix P q (fun _ => 0)) {T : ℝ} (ht : 0 < T)
    (w : I → ℝ) (hw : ∑ i, w i ≤ T) (hp : ∀ i, 0 ≤ w i)
    (u : I → Signal A) (h : ∀ i, Mix P q (u i)) :
    Mix P q (fun x => (∑ i, w i*u i x)/T) := by
  let c : Option I → ℝ := fun o => Option.elim o (1-(∑ i, w i)/T) (fun i => w i/T)
  let a : Option I → Signal A := fun o => Option.elim o (fun _ => 0) u
  have pos (i : Option I) : 0 ≤ c i := by
    cases i with
    | none => exact sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by simpa))
    | some i => exact div_nonneg (hp i) ht.le
  have sum : ∑ i, c i = 1 := by simp [c,← sum_div]
  have alg (i) : Mix P q (a i) := by cases i;exact hz;exact h _
  simpa [a,c,div_mul_eq_mul_div,← sum_div] using Mix.average c pos sum a alg

theorem Tree.pad (h : Tree A q p) (hl : q ≤ r) : Tree A r p := by
  induction h generalizing r with
  | leaf => exact .leaf _ _
  | query i _ _ ih ih' =>
    cases r with
    | zero => omega
    | succ r => exact .query i (ih (by omega)) (ih' (by omega))

theorem Tree.flip (h : Tree A q p) : Tree A q (fun x => -p x) := by
  induction h with
  | leaf _ b =>
    simpa only [sign_add,sign_one,mul_neg_one] using Tree.leaf (A:=A) _ (b+1)
  | query i _ _ ih ih' =>
    convert Tree.query i ih ih' using 1
    ext x; dsimp only; split <;> rfl

theorem Tree.times (h : Tree A q p) (i : Option A) :
    Tree A (q+1) (fun x => address x i*p x) := by
  cases i with
  | none => simpa [address] using h.pad (Nat.le_succ q)
  | some i =>
    have e (x : Cube A) : address x (some i)*p x = if x i = 0 then p x else -p x := by
      simp [address,sign,ite_mul]
    simp only [e]
    exact Tree.query i h h.flip

theorem Tree.prepend (h : Tree A q p) (u : Path A r) :
    Tree A (r+q) (fun x => phase u x*p x) := by
  induction r with
  | zero => simpa [phase]
  | succ r ih =>
    rw [Nat.succ_add]
    simp only [phase_split,mul_assoc]
    exact (ih _).times _

theorem Tree.pair (a b : Path A q) :
    Tree A (2*q) (fun x => phase a x*phase b x) := by
  have h : Tree A 0 (fun _ => 1) := by simpa using Tree.leaf (A:=A) 0 0
  simpa [two_mul] using (h.prepend b).prepend a

theorem simulate {T : ℝ} (ht : 0 < T) (w : I → ℝ) (hw : ∑ i, |w i| ≤ T)
    (u : I → Signal A) (h : ∀ i, Tree A q (u i)) :
    classical A q (fun x => (∑ i, w i*u i x)/T) := by
  let a (i : I) := if 0 ≤ w i then u i else fun x => -u i x
  have alg (i) : classical A q (a i) := by
    unfold a
    split
    · exact Mix.pure (h i)
    exact Mix.pure (h i).flip
  have eq (x : Cube A) (i : I) : |w i| *a i x = w i*u i x := by
    unfold a
    split
    · rename_i h;rw [abs_of_nonneg h]
    rename_i h;rw [abs_of_neg (not_le.mp h),neg_mul_neg]
  have hz : classical A q (fun _ => 0) := Mix.fair
    (.pure (by simpa using Tree.leaf (A:=A) q 0)) (.pure (by simpa using Tree.leaf (A:=A) q 1))
  simpa only [classical,eq] using Mix.weighted hz ht (fun i => |w i|) hw (fun i => abs_nonneg _) a alg

end WeakQueries
