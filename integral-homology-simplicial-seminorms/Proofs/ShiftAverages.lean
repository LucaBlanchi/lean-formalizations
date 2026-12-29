module

public import Proofs.ShiftMeasures
public import Proofs.ShiftFloors

@[expose] public section

namespace ZeroSeminorm.Encoding

open MeasureTheory
noncomputable section

variable {D : Data} {y : ℕ → ℝ} (m : Mean)

instance pointBorel : BorelSpace Point :=
  by apply Pi.borelSpace

theorem cast_cont {S : Type} [TopologicalSpace S] {f : S → ℤ} (hf : Continuous f) :
    Continuous (fun x => (f x:ℝ)) :=
  (show Continuous (fun a : ℤ => (a:ℝ)) from continuous_of_discreteTopology).comp hf

instance instCompactSpace (D : Data) : CompactSpace (space D) :=
  isCompact_iff_compactSpace.mp (compact D)

def column (D : Data) (i : ℕ) (x : space D) : ℝ := primary x.val 0 i

def auxiliary (D : Data) (j : ℕ) (x : space D) : ℝ := height x.val 0 j

theorem column_continuous (D : Data) (i : ℕ) : Continuous (column D i) :=
  cast_cont ((continuous_primary 0 i).comp (continuous_subtype_val (p:=fun x => x ∈ space D)))

theorem auxiliary_continuous (D : Data) (i : ℕ) : Continuous (auxiliary D i) :=
  cast_cont ((continuous_height 0 i).comp (continuous_subtype_val (p:=fun x => x ∈ space D)))

def encoded (D : Data) := {y : ℕ → ℝ | ∃ μ : Measure (space D), IsProbabilityMeasure μ ∧
  MeasurePreserving (advance D 1) μ μ ∧ ∀ i, ∫ x, column D i x ∂μ = y i}

theorem floor_mean (D : Data) (y : ℕ → ℝ) (i : ℕ) :
    m.avg (fun k => (primary (code D y) k i:ℝ)) = y i := by
  let e (k : ℤ) := Int.fract ((k:ℝ)*y i)
  have he (k) : ‖e k‖ ≤ 1 := by
    unfold e
    rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have H := m.invariant e 1 he (-1)
  simp only [sub_neg_eq_add] at H
  have eq : (fun k => (primary (code D y) k i:ℝ)) =
      (fun _ : ℤ => y i) + e - (fun k => e (k+1)) := by
    funext k
    simp only [e,Int.fract,primary,code,cuts,Int.cast_sub,Int.cast_add,Int.cast_one,
      Pi.add_apply,Pi.sub_apply]
    ring
  rw [eq,map_sub,map_add,H,m.const,add_sub_cancel_right]

theorem realized (h : y ∈ body D) : y ∈ encoded D := by
  obtain ⟨m⟩ := mean_exists
  let x : space D := ⟨code D y,code_mem h⟩
  let orb (k : ℤ) := advance D k x
  have he (k : ℤ) : advance D 1 (orb k) = orb (k+1) := by
    apply Subtype.ext
    funext t
    change x.val (t+1+k) = x.val (t+(k+1))
    rw [add_right_comm,add_assoc]
  refine ⟨_,empirical_probability m orb,empirical_invariant m orb (advance_continuous _ _) he,?_⟩
  intro i
  rw [integral_empirical m orb (column_continuous _ _)]
  have he' : (fun t => column D i (orb t)) = fun t => (primary (code D y) t i:ℝ) := by
    funext t
    change (primary (code D y) (0+t) i:ℝ) = _
    rw [zero_add]
  rw [he',floor_mean]

end
end ZeroSeminorm.Encoding
