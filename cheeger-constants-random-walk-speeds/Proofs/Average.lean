module

public import Proofs.Rebuild

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

variable {ι H : Type} [Group H] {b : ι → H}
variable [Fintype ι] [Nonempty ι]

variable {C : Type} [Fintype C] [Lane C]
omit [Fintype ι] [Nonempty ι] in
lemma penalty_avg (R T : Rules C) {y : H} {s : List (Option ι)} (hy : y ∈ foot b 1 s) :
    (fill (Token C) s).avg (fun a => penalty b R T s a y) ≤ charge R T (holds b y 1 s) := by
  let f (u) : ℝ := if Bad R T u then 1 else 0
  let k := holds b y 1 s
  have pos (u) : 0 ≤ f u := by unfold f; split <;> norm_num
  have step (a : List (Step (Token C) ι)) : penalty b R T s a y =
      k * f (localWord b y 1 a) +
      2 * (f (localWord b y 1 a) * (detour b (finish b 1 s) (fun z => markBit b z 1 a) y : ℝ)) := by
    unfold penalty f k
    split <;> simp
  have eq (u) : (if Bad R T u then (k:ℝ)+4 else 0) = (k:ℝ)*f u + 4*f u := by
    unfold f; split <;> simp
  change _ ≤ (words (Token C) k).avg (fun u => if Bad R T u then (k:ℝ)+4 else 0)
  simp only [step,eq,Trial.avg_add,Trial.avg_mul]
  rw [fill_local b y 1 s f]
  refine add_le_add le_rfl ?_
  have non : 0 ≤ (words (Token C) k).avg f :=
    ((words (Token C) _).all_of_forall (fun _ => True.intro)).lower (fun u _ => pos u)
  exact (mul_le_mul_of_nonneg_left (fill_detour b y 1 hy f pos) (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) non)

def moment (b : ι → H) (x : H) (s : List (Option ι)) (r : ℝ) :=
  ∑ y ∈ foot b x s, r ^ holds b y x s

def exactSites (b : ι → H) (x : H) (s : List (Option ι)) (k : ℕ) :=
  ∑ y ∈ foot b x s, if holds b y x s = k then (1:ℝ) else 0

def gap (b : ι → H) (R T : Rules C) (n : ℕ) :=
  travel (act b (letter R)) n - travel (act b (letter T)) n

variable {R T : Rules C}
lemma gap_upper (hs : Sym b) {B r : ℝ}
    (h : ∀ k, charge R T k ≤ B * r^k) (n : ℕ) :
    gap b R T n ≤ B*((plan (Token C) ι).runs n).avg (fun s => moment b 1 s r) := by
  unfold gap travel
  rw [← Trial.avg_sub,disintegrate,← Trial.avg_mul]
  refine Trial.mono _ fun s => ?_
  refine ((fill_all s).mono fun _ e => cost_upper hs R T e).trans ?_
  rw [Trial.avg_sum,moment,mul_sum]
  exact sum_le_sum fun y hy => (penalty_avg R T hy).trans (h _)

lemma gap_lower [DecidableEq C] (hs : Sym b) (incl : R ⊆ T) {n : ℕ} (hn : 0 < n)
    (r : ∀ w : List C, w.length = n → w ∉ R)
    (t : ∀ w : List C, w.length = n → w ∈ T) (N : ℕ) :
    ((Fintype.card C:ℝ)^n/(Fintype.card (Token C):ℝ)^(2*n+3)) * ((plan (Token C) ι).runs N).avg
      (fun s => exactSites b 1 s (2*n+3)) ≤ gap b R T N := by
  unfold gap travel
  rw [← Trial.avg_sub,disintegrate,← Trial.avg_mul]
  refine Trial.mono _ fun s => ?_
  refine le_trans ?_ ((fill_all s).mono fun _ e => cost_lower hs incl hn r t e)
  rw [Trial.avg_sum,exactSites,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [fill_local b y 1 s (fun u => if u ∈ specials C n then (1:ℝ) else 0)]
  split
  next e => rw [e,mul_one,specials_prob]
  rw [mul_zero]
  exact (Trial.runs_length ..).lower fun _ _ => by split <;> norm_num

end Cheeger.Speed.Route
