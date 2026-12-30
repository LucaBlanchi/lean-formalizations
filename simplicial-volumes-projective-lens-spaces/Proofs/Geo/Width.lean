module

public import Proofs.Geo.Center

/-! Oscillation of affine scalar functions under one coning step. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {v : Vec (m+1)} {D E : ℝ}

def Osc (v : Vec (m+1)) (D : ℝ) := ∀ i j, v i - v j ≤ D

def ratio (m : ℕ) := (m:ℝ) / (m+1)

lemma ratio_nonneg (m : ℕ) : 0 ≤ ratio m := by unfold ratio;positivity
lemma ratio_lt (m : ℕ) : ratio m < 1 := by
  rw [ratio,div_lt_iff₀ (by positivity)]
  linarith

lemma ratio_step (m : ℕ) : ratio m ≤ ratio (m+1) := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_succ]
  linarith

lemma Osc.nonneg (h : Osc v D) : 0 ≤ D := by simpa using h 0 0
lemma Osc.mono (h : Osc v D) (p : D ≤ E) : Osc v E := fun i j => (h i j).trans p

lemma eval_upper (x : Body (m+1)) (h : ∀ i, v i ≤ D) : eval v x ≤ D := by
  have t := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (h i)
    (x.weights_nonneg i))
  rwa [←sum_mul,StdSimplex.total_of_fintype,one_mul] at t

lemma eval_lower (x : Body (m+1)) (h : ∀ i, D ≤ v i) : D ≤ eval v x := by
  have t := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (h i)
    (x.weights_nonneg i))
  rwa [←sum_mul,StdSimplex.total_of_fintype,one_mul] at t

lemma Osc.eval_diff (h : Osc v D) (x y : Body (m+1)) : eval v x - eval v y ≤ D := by
  rw [sub_le_iff_le_add]
  apply eval_upper
  intro i
  rw [←sub_le_iff_le_add']
  exact eval_lower y fun j => sub_le_comm.mp (h i j)

lemma eval_center (v : Vec (m+1)) :
    eval v (center m) = (∑ i, v i)/((m:ℝ)+1) := by
  simp [eval,sum_mul,div_eq_mul_inv,mul_comm]

lemma sum_delta (v : Vec (m+1)) (h : ∀ j, v j ≤ D) (i : Fin (m+1)) (e : v i = 0) :
    ∑ j, v j ≤ m*D := by
  rw [←add_sum_erase _ v (mem_univ i),e,zero_add]
  have t := sum_le_sum (s:=univ.erase i) (fun j _ => h j)
  simpa [card_erase_of_mem] using t

lemma Osc.center_diff (h : Osc v D) (x : Body (m+1)) :
    eval v (center m) - eval v x ≤ ratio m*D ∧
    eval v x - eval v (center m) ≤ ratio m*D := by
  rw [eval_center,ratio,div_mul_eq_mul_div]
  constructor
  · rw [sub_le_comm]
    apply eval_lower
    intro i
    have q := sum_delta (fun j => v j-v i) (fun j => h j i) i (sub_self _)
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at q
    rw [←sub_div,div_le_iff₀ (by positivity)]
    linarith
  rw [sub_le_iff_le_add]
  apply eval_upper
  intro i
  have q := sum_delta (fun j => v i-v j) (fun j => h i j) i (sub_self _)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at q
  rw [←add_div,le_div_iff₀ (by positivity)]
  linarith

def Narrows (x : Sing (Body (m+1)) (m+1)) (r : ℝ) :=
  ∀ (v : Vec (m+1)) (D : ℝ), Osc v D →
    ∃ w : Vec (m+1), Osc w (r*D) ∧ ∀ t, eval v (run x t) = eval w t

lemma Narrows.compose {x y : Sing (Body (m+1)) (m+1)} {r s : ℝ}
    (h : Narrows x r) (g : Narrows y s) : Narrows (post (run x) y) (s*r) := by
  intro v D hv
  obtain ⟨w,hw,ew⟩ := h v D hv
  obtain ⟨p,hp,ep⟩ := g w _ hw
  refine ⟨p,by rw [mul_assoc];exact hp,fun t => ?_⟩
  rw [run_post,ContinuousMap.comp_apply,ew,ep]

lemma narrows_id (m : ℕ) : Narrows (model (m+1)) 1 :=
  fun v _ h => ⟨v,by rw [one_mul];exact h,fun _ => rfl⟩

end CyclicBar.Geo
