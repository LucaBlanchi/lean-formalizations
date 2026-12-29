module

public import Proofs.LawDensity
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Real MeasureTheory Finset Function
open scoped NNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MeasurableSpace X]

def resample (S : Finset ι) (a x : ι → X) : ι → X := fun i => if i∈S then x i else a i

omit [MeasurableSpace X] in
theorem prod_active (w : ι → X → ℝ) (i : ι) (hw : ∀ t, w i t=1) (c : X → ℝ) (x : ι → X) :
    (∏ j, w j (x j))*c (x i) = ∏ j, update w i c j (x j) := by
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase univ
    (fun j => update w i c j (x j)) (mem_univ i),hw,one_mul,mul_comm,update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [update_of_ne (mem_erase.mp hj).1]

theorem resample_mean {μ : Measure X} [IsProbabilityMeasure μ] {a b : X} {q : X → ℝ}
    (hi : Integrable q μ) (hc : ∫ t, q t ∂μ = 0)
    (F : (ι → X) → ℝ)
    (hF : ∀ i w x, F (update w i x) = F (update w i b) + q x*(F (update w i a)-F (update w i b))) :
    let ν := Measure.pi (fun _ : ι => μ)
    Integrable F ν ∧ (∫ x, F x ∂ν) = F (fun _ => b) := by
  let ν := Measure.pi (fun _ : ι => μ)
  let W (w : ι → X → ℝ) (x : ι → X) := ∏ j, w j (x j)
  let G (s : Finset ι) (y : ι → X) (w : ι → X → ℝ) (x : ι → X) :=
    W w x * F (resample s y x)
  have he (s : Finset ι) (y : ι → X) (w : ι → X → ℝ)
      (hw : ∀ j, Integrable (w j) μ) (hu : ∀ j ∈ s, ∀ t, w j t = 1) :
      Integrable (G s y w) ν ∧
      (∫ x, G s y w x ∂ν) = (∏ j, ∫ t, w j t ∂μ) * F (resample s y (fun _ => b)) := by
    induction s using Finset.induction_on generalizing y w with
    | empty =>
      have hh : G ∅ y w = fun x => W w x * F y := by funext x;rw [show G ∅ y w x = W w x * F (resample ∅ y x) from rfl,show resample ∅ y x=y by ext;simp [resample]]
      have hv : Integrable (W w) ν := Integrable.fintype_prod hw
      rw [hh,integral_mul_const,show resample ∅ y (fun _ => b)=y from by ext;simp [resample]]
      exact ⟨hv.mul_const _,congrArg (· * F y) (integral_fintype_prod_eq_prod w)⟩
    | @insert i s hni ih =>
      have hv : ∀ j ∈ s, ∀ t, w j t=1 := fun j hj => hu j (mem_insert_of_mem hj)
      let w' := update w i q
      have hw' (j : ι) : Integrable (w' j) μ := by
        by_cases hj : j=i
        · subst j;simpa [w'] using hi
        simpa [w',hj] using hw j
      have hv' (j : ι) (hj : j∈s) (t : X) : w' j t=1 := by
        have hji : j≠i := by rintro rfl;contradiction
        rw [show w' j=w j from update_of_ne hji _ _];exact hv _ hj t
      have hz : (∏ j, ∫ t, w' j t ∂μ) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [w',hc])
      have h1 := ih (update y i b) w hw hv
      have h2 := ih (update y i a) w' hw' hv'
      have h3 := ih (update y i b) w' hw' hv'
      have hs (x : ι → X) (c : X) : resample s (update y i c) x = update (resample s y x) i c := by
        funext j
        by_cases hj : j=i
        · subst j;simp [resample,hni]
        simp [resample,hj]
      have ht (x : ι → X) : resample (insert i s) y x = update (resample s y x) i (x i) := by
        funext j
        by_cases hj : j=i
        · subst j;simp [resample]
        simp [resample,hj]
      have heq : G (insert i s) y w =
          fun x => G s (update y i b) w x + (G s (update y i a) w' x-G s (update y i b) w' x) := by
        funext x
        have hwx : W w' x = W w x*q (x i) := (prod_active w i (hu i (mem_insert_self _ _)) q x).symm
        unfold G
        rw [ht,hs,hs,hF i _ (x i),hwx];ring
      rw [heq]
      refine ⟨h1.1.add (h2.1.sub h3.1),?_⟩
      dsimp only
      rw [integral_add (g:=fun x => G s (update y i a) w' x - G s (update y i b) w' x)
        h1.1 (h2.1.sub h3.1),integral_sub h2.1 h3.1,h1.2,h2.2,h3.2,hz,
        zero_mul,zero_mul,sub_zero,add_zero,ht,hs]
  have hr (x : ι → X) : resample univ (fun _ => a) x = x := by ext;simp [resample]
  simpa [G,hr,W,ν] using he univ (fun _ => a) (fun _ _ => 1)
    (fun _ => integrable_const _) (by simp)

end ManovaMoments
