module

public import Proofs.Trial
public import Mathlib.Analysis.Subadditive

@[expose] public noncomputable section

namespace Cheeger.Speed
open Finset Classical Filter
variable {α β G : Type} [Group G]

namespace Trial
variable (t : Trial α)

def runs : ℕ → Trial (List α)
  | 0 => pure []
  | n+1 => t.bind fun a => (runs n).map (List.cons a)

@[simp] theorem runs_zero (f : List α → ℝ) : (t.runs 0).avg f = f [] := rfl
theorem runs_succ (n : ℕ) (f : List α → ℝ) :
    (t.runs (n+1)).avg f = t.avg (fun a => (t.runs n).avg (fun w => f (a::w))) := by
  simp only [runs,avg_bind,avg_map]

theorem runs_length (n : ℕ) : (t.runs n).All (fun w => w.length = n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [runs,all_bind]
    exact t.all_of_forall (fun a => (all_map _ _ _).mpr (ih.imp (by simp)))

theorem runs_add (m n : ℕ) (f : List α → ℝ) :
    (t.runs (m+n)).avg f =
      (t.runs m).avg (fun v => (t.runs n).avg (fun w => f (v++w))) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih => simp only [Nat.succ_add,runs_succ,ih,List.cons_append]

theorem runs_last (n : ℕ) (f : List α → ℝ) :
    (t.runs (n+1)).avg f = (t.runs n).avg (fun w => t.avg (fun a => f (w++[a]))) := by
  rw [runs_add]; simp only [runs_succ,runs_zero]

theorem runs_reverse (n : ℕ) (f : List α → ℝ) :
    (t.runs n).avg (fun w => f w.reverse) = (t.runs n).avg f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [runs_succ,runs_last]
    conv_rhs => rw [interchange]
    exact congr _ fun a => by simp only [List.reverse_cons]; exact ih (fun w => f (w++[a]))

theorem runs_map (g : α → β) (n : ℕ) (f : List β → ℝ) :
    ((t.map g).runs n).avg f = (t.runs n).avg (fun w => f (w.map g)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [runs_succ,avg_map,ih,List.map_cons]

theorem runs_congr {u : Trial α} (e : ∀ g, t.avg g = u.avg g) (n : ℕ) (f : List α → ℝ) :
    (t.runs n).avg f = (u.runs n).avg f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [runs_succ,e,ih]

end Trial

def val (g : α → G) (w : List α) := (w.map g).prod
@[simp] lemma val_nil (g : α → G) : val g [] = 1 := rfl
@[simp] lemma val_cons (g : α → G) (a : α) (w : List α) : val g (a::w) = g a * val g w := rfl
@[simp] lemma val_append (g : α → G) (v w : List α) : val g (v++w) = val g v * val g w := by
  simp [val]

variable {S : Finset G} {g : α → G} {n : ℕ} {a b : G}

lemma path_val (h : ∀ i, g i ∈ S) (w : List α) : Path S w.length (val g w) := by
  induction w with
  | nil => exact .nil
  | cons i _ ih => exact .step (h i) ih

lemma Path.word (p : Path S n a) (h : ∀ s ∈ S, ∃ i, g i = s) :
    ∃ w, w.length = n ∧ val g w = a := by
  induction p with
  | nil => exact ⟨[],rfl,rfl⟩
  | step hs _ ih =>
    obtain ⟨w,rfl,rfl⟩ := ih
    obtain ⟨i,rfl⟩ := h _ hs
    exact ⟨i::w,rfl,rfl⟩

lemma Path.mul {m} (p : Path S n a) (q : Path S m b) : Path S (n+m) (a*b) := by
  induction p with
  | nil => simpa
  | step hs _ ih => rw [Nat.succ_add,mul_assoc]; exact .step hs ih

lemma Path.inverse (p : Path S n a) (inv : ∀ s ∈ S, s⁻¹ ∈ S) : Path S n a⁻¹ := by
  induction p with
  | nil => rw [inv_one]; exact .nil
  | step hs _ ih =>
    rw [mul_inv_rev]
    exact ih.mul (by simpa using Path.step (inv _ hs) Path.nil)

theorem reachable (hs : GoodMark S) (a : G) : Path S (length S a) a := by
  have ha : a ∈ Subgroup.closure (S : Set G) := hs.2.2.symm ▸ Subgroup.mem_top a
  suffices ∃ n, Path S n a from this.elim fun _ e => e.minimal
  induction ha using Subgroup.closure_induction with
  | mem s hs => exact ⟨1,by simpa using Path.step (S := S) (s := s) hs Path.nil⟩
  | one => exact ⟨0,.nil⟩
  | mul _ _ _ _ hp hq => exact ⟨_,hp.choose_spec.mul hq.choose_spec⟩
  | inv _ _ hp => exact ⟨_,hp.choose_spec.inverse hs.2.1⟩

variable [Fintype α]
def alphabetSet (g : α → G) : Finset G := univ.image g

omit [Group G] in
lemma mark_mem (g : α → G) (i) : g i ∈ alphabetSet g := mem_image_of_mem _ (mem_univ _)

lemma shortest (g : α → G) (w : List α) :
    ∃ u, u.length = length (alphabetSet g) (val g w) ∧ val g u = val g w :=
  (path_val (mark_mem g) w).minimal.word (by
    intro s hs
    obtain ⟨i,_,e⟩ := mem_image.mp hs
    exact ⟨i,e⟩)

def wordCost (g : α → G) (w : List α) : ℕ := length (alphabetSet g) (val g w)

lemma size_le (g : α → G) (w : List α) : wordCost g w ≤ w.length := (path_val (mark_mem g) w).upper

lemma size_le_of_eq {u w : List α} (e : val g u = val g w) : wordCost g w ≤ u.length := by
  rw [wordCost,← e]
  exact size_le g u

lemma size_add (g : α → G) (v w : List α) : wordCost g (v++w) ≤ wordCost g v + wordCost g w := by
  rw [wordCost,val_append]
  exact ((path_val (mark_mem g) v).minimal.mul (path_val (mark_mem g) w).minimal).upper

variable [Nonempty α]

abbrev words (α : Type) [Fintype α] [Nonempty α] (n : ℕ) := (Trial.uniform α).runs n

lemma mean_words (ig : Function.Injective g) (n : ℕ) (f : G → ℝ) :
    mean (alphabetSet g) n f = (words α n).avg (fun w => f (val g w)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [mean,ih]
    conv_rhs => rw [Trial.runs_succ,Trial.interchange]
    simp only [alphabetSet,sum_image ig.injOn,card_image_of_injective _ ig,card_univ,
      Trial.avg_uniform,val_cons,words]

def travel (g : α → G) (n : ℕ) := (words α n).avg (fun w => (wordCost g w : ℝ))

theorem travel_subadditive (g : α → G) : Subadditive (travel g) := by
  intro m n
  unfold travel words
  rw [Trial.runs_add]
  have h (v : List α) (w : List α) :
      (wordCost g (v++w) : ℝ) ≤ wordCost g v + wordCost g w := by exact_mod_cast size_add g v w
  refine le_trans (Trial.mono _ fun v => Trial.mono _ (h v)) ?_
  simp only [Trial.avg_add,Trial.avg_const,le_refl]

def rate (g : α → G) := (travel_subadditive g).lim

lemma travel_bdd (g : α → G) : BddBelow (Set.range fun n => travel g n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg ((Trial.runs_length _ n).lower (fun _ _ => by positivity)) (by positivity)

lemma rate_le (g : α → G) (hn : n ≠ 0) : rate g ≤ travel g n / n :=
  (travel_subadditive g).lim_le_div (travel_bdd g) hn

lemma rate_limit (g : α → G) :
    Tendsto (fun n => travel g n / n) atTop (nhds (rate g)) :=
  (travel_subadditive g).tendsto_lim (travel_bdd g)

lemma has_rate (ig : Function.Injective g) : HasSpeed (alphabetSet g) (rate g) := by
  unfold HasSpeed
  simp only [mean_words ig]
  exact rate_limit g

lemma rate_bounds (g : α → G) : 0 ≤ rate g ∧ rate g ≤ 1 := by
  constructor
  · apply ge_of_tendsto' (rate_limit g)
    intro n
    exact div_nonneg ((Trial.runs_length _ n).lower (fun _ _ => by positivity)) (by positivity)
  have := rate_le g (show 1 ≠ 0 by decide)
  simp only [Nat.cast_one,div_one] at this
  exact this.trans ((Trial.runs_length _ 1).upper fun w e => by exact_mod_cast (size_le g w).trans_eq e)

end Cheeger.Speed
