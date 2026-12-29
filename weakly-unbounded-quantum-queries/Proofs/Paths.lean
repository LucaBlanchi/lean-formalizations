module

public import Proofs.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Query-path expansions. The sum of squared lengths is one even in an
adaptive computation, before combining equal parity characters. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A W I : Type} [Fintype W] [Fintype I] [Fintype A] {q r : ℕ}

def slice (p : W → I) (v : W → ℝ) (i : I) := fun j => if p j = i then v j else 0

theorem slice_norm (p : W → I) (v : W → ℝ) :
    ∑ i, inner (slice p v i) (slice p v i) = inner v v := by
  unfold inner slice
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by simp

omit [Fintype I] in
theorem slice_orthogonal (p : W → I) (v : W → ℝ) (i j : I) (h : i ≠ j) :
    inner (slice p v i) (slice p v j) = 0 := by
  unfold inner slice
  exact sum_eq_zero fun a _ => by split_ifs <;> simp_all

omit [Fintype W] in
theorem slice_sum (p : W → I) (v : W → ℝ) (c : I → ℝ) :
    ∑ i, c i • slice p v i = fun j => c (p j)*v j := by
  ext j
  simp [Finset.sum_apply,slice]

structure Representation (v : Cube A → W → ℝ) (a : Path A q → W → ℝ) : Prop where
  expr : ∀ x, v x = ∑ p, phase p x • a p
  norm : ∑ p, inner (a p) (a p) = 1

theorem expand_run {v : Cube A → W → ℝ} (h : Run A W q v) :
    ∃ a : Path A q → W → ℝ, Representation v a := by
  induction h with
  | start v hv =>
    refine ⟨fun _ => v,?_,?_⟩
    · intro x
      simp [phase]
    simp [hv]
  | @free q v _ U ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨fun p => U.act (a p),?_,?_⟩
    · intro x
      rw [ha.expr,map_sum]
      exact sum_congr rfl fun i _ => map_smul _ _ _
    simp only [U.preserve,ha.norm]
  | @query q v _ p ih =>
    obtain ⟨a,ha⟩ := ih
    let e : Option A × Path A q ≃ Path A (q+1) := Fin.consEquiv (fun _ : Fin (q+1) => Option A)
    let b (t : Path A (q+1)) := slice p (a (e.symm t).2) (e.symm t).1
    have eq (i : Option A) (t : Path A q) : b (e (i,t)) = slice p (a t) i := by simp [b]
    refine ⟨b,?_,?_⟩
    · intro x
      rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm]
      have hp (i : Option A) (t : Path A q) :
          phase (e (i,t)) x = address x i * phase t x := phase_cons x i t
      simp only [eq,hp,mul_smul]
      ext j
      rw [ha.expr]
      simp [Finset.sum_apply,slice,mul_sum,-Fintype.sum_option]
    rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm]
    simp only [eq,slice_norm,ha.norm]

theorem expand_batch {v : Cube A → W → ℝ} (h : Batch A W q v) :
    ∃ a : Path A q → W → ℝ, Representation v a ∧
      ∀ p t, p ≠ t → inner (a p) (a t) = 0 := by
  obtain ⟨u,p,U,hu,hv⟩ := h
  refine ⟨fun i => U.act (slice p u i),⟨?_,?_⟩,?_⟩
  · intro x
    rw [hv,← slice_sum p u (fun i => phase i x),map_sum]
    exact sum_congr rfl fun _ _ => map_smul _ _ _
  · simp only [U.preserve,slice_norm,hu]
  intro i j h
  rw [U.preserve,slice_orthogonal p u i j h]

theorem path_card (A : Type) [Fintype A] (q : ℕ) :
    Fintype.card (Path A q) = (Fintype.card A+1)^q := by
  simp [Path]

theorem total_length {u : I → W → ℝ} (hu : ∑ i, inner (u i) (u i) = 1) :
    ∑ i, Real.sqrt (inner (u i) (u i)) ≤ Real.sqrt (Fintype.card I) := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : I => 1)
    (fun i => Real.sqrt (inner (u i) (u i)))
  simpa [Real.sq_sqrt (inner_pos _),hu] using hh

theorem orthogonal_sum {u : I → W → ℝ} (hu : ∑ i, inner (u i) (u i) = 1)
    (ho : ∀ i j, i ≠ j → inner (u i) (u j) = 0) (v : W → ℝ) :
    ∑ i, |inner v (u i)| ≤ Real.sqrt (inner v v) := by
  let c (i : I) : ℝ := if 0 ≤ inner v (u i) then 1 else -1
  let w := ∑ i, c i • u i
  have rw' (i : I) : inner (u i) w = c i*inner (u i) (u i) := by
    rw [inner_comm,inner_sum,sum_eq_single i]
    · intro j _ hj
      rw [ho _ _ hj,mul_zero]
    · simp
  have u' : inner w w = 1 := by
    rw [show w = ∑ i, c i • u i from rfl,inner_sum]
    refine Eq.trans (sum_congr rfl ?_) hu
    intro i _
    change c i * inner (u i) w = _
    rw [rw',← mul_assoc,show c i*c i=1 by unfold c;split <;> norm_num,one_mul]
  have e : inner w v = ∑ i, |inner v (u i)| := by
    rw [inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_comm (u i) v]
    unfold c
    split
    · rename_i h;rw [abs_of_nonneg h,one_mul]
    rename_i h;rw [abs_of_neg (not_le.mp h),neg_one_mul]
  have h := (le_abs_self _).trans (inner_cs w v)
  rwa [u',Real.sqrt_one,one_mul,e] at h

end WeakQueries
