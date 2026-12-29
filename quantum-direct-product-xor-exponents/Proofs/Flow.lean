module

public import Proofs.Gram
public import Proofs.Quantum
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact trace sections of the cone of discounted Gram identities. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]

abbrev Record (X : Type) := Kernel X × ℝ
abbrev Witness (X Y A : Type) := (Y → X → Vec X) × (A → X → Vec X)

def signAt (enc : X → Cube A) (i : A) (x : X) := phase (enc x) (some i)

def balance (enc : X → Cube A) (D : Y → MetricForm X) (z : ℝ) :
    ((Y → Kernel X) × (A → Kernel X)) →ₗ[ℝ] Record X where
  toFun w := (fun x y => (∑ a,w.1 a x y) +
    ∑ i,(1-z^2*signAt enc i x*signAt enc i y)*w.2 i x y,
    ∑ a,D a (w.1 a))
  map_add' u v := by
    refine Prod.ext ?_ ?_
    · ext;simp [mul_add,sum_add_distrib];ring
    simp [sum_add_distrib]
  map_smul' c w := by
    refine Prod.ext ?_ ?_
    · ext;simp [mul_left_comm _ c,mul_sum,mul_add]
    simp [mul_sum]

def report (enc : X → Cube A) (D : Y → MetricForm X) (z : ℝ) (w : Witness X Y A) :=
  balance enc D z (fun a => gram (w.1 a),fun i => gram (w.2 i))

def traceF : Record X →ₗ[ℝ] ℝ where
  toFun v := ∑ x,v.1 x x
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

variable (enc : X → Cube A) (D : Y → MetricForm X) (z : ℝ)

def slice := {v : Record X | traceF v = Fintype.card X ∧ ∃ w,report enc D z w = v}

theorem continuous_report : Continuous (report enc D z) := by
  have hc : Continuous (balance enc D z) := LinearMap.continuous_of_finiteDimensional _
  refine hc.comp ?_
  unfold gram dot
  fun_prop

theorem report_combo (u v : Witness X Y A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ w,report enc D z w = a • report enc D z u + b • report enc D z v := by
  choose c hc using fun y => psd_combo (u.1 y) (v.1 y) ha hb
  choose d hd using fun i => psd_combo (u.2 i) (v.2 i) ha hb
  refine ⟨(c,d),?_⟩
  unfold report
  rw [← map_smul,← map_smul,← map_add]
  exact congrArg (balance enc D z) (Prod.ext (funext hc) (funext hd))

theorem convex_slice : Convex ℝ (slice enc D z) := by
  rintro x ⟨hx,u,rfl⟩ y ⟨hy,v,rfl⟩ a b ha hb he
  refine ⟨?_,report_combo enc D z u v ha hb⟩
  rw [map_add,map_smul,map_smul,hx,hy,← add_smul,he,one_smul]

theorem report_diag (w : Witness X Y A) (x : X) :
    (report enc D z w).1 x x = (∑ a,dot (w.1 a x) (w.1 a x)) +
      ∑ i,(1-z^2)*dot (w.2 i x) (w.2 i x) := by
  change _ + ∑ i,(1-z^2*signAt enc i x*signAt enc i x)*gram (w.2 i) x x = _
  simp only [signAt,mul_assoc (z^2),phase_sq,mul_one,gram]

theorem report_bound (hz : 0 < z) (hz' : z < 1)
    (w : Witness X Y A) (ht : traceF (report enc D z w) = Fintype.card X) :
    ∀ x, (∀ a i, |w.1 a x i| ≤ Fintype.card X + 1) ∧
      (∀ j i, |w.2 j x i| ≤ (Fintype.card X:ℝ)/(1-z^2)+1) := by
  intro x
  have h : 0 < 1-z^2 := by nlinarith
  have ha (a : Y) := dot_nonneg (w.1 a x)
  have hi (j : A) := mul_nonneg h.le (dot_nonneg (w.2 j x))
  have he : (report enc D z w).1 x x ≤ Fintype.card X := by
    rw [← ht]
    apply single_le_sum (f:=fun y => (report enc D z w).1 y y) _ (mem_univ x)
    intro y _
    rw [report_diag]
    exact add_nonneg (sum_nonneg fun _ _ => dot_nonneg _)
      (sum_nonneg fun _ _ => mul_nonneg h.le (dot_nonneg _))
  rw [report_diag] at he
  constructor
  · intro a i
    have hu := (dot_entry (w.1 a x) i).trans ((single_le_sum (f:=fun t => dot (w.1 t x) (w.1 t x))
      (fun t _ => ha t) (mem_univ a)).trans
        ((le_add_of_nonneg_right (sum_nonneg fun t _ => hi t)).trans he))
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (w.1 a x i+1)],by nlinarith [sq_nonneg (w.1 a x i-1)]⟩
  intro j i
  have hu : dot (w.2 j x) (w.2 j x) ≤ (Fintype.card X:ℝ)/(1-z^2) := by
    rw [le_div_iff₀ h,mul_comm]
    exact (single_le_sum (f:=fun t => (1-z^2)*dot (w.2 t x) (w.2 t x)) (fun t _ => hi t)
      (mem_univ j)).trans ((le_add_of_nonneg_left (sum_nonneg fun t _ => ha t)).trans he)
  have := (dot_entry (w.2 j x) i).trans hu
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (w.2 j x i+1)],by nlinarith [sq_nonneg (w.2 j x i-1)]⟩

theorem compact_slice (hz : 0 < z) (hz' : z < 1) : IsCompact (slice enc D z) := by
  let c : Witness X Y A := (fun _ _ _ => Fintype.card X + 1,
    fun _ _ _ => (Fintype.card X:ℝ)/(1-z^2)+1)
  let t := {w : Witness X Y A | traceF (report enc D z w) = Fintype.card X}
  have ht : IsClosed t := isClosed_eq ((LinearMap.continuous_of_finiteDimensional traceF).comp
    (continuous_report enc D z)) continuous_const
  have hk : IsCompact t := by
    refine (isCompact_Icc (a:=-c) (b:=c)).of_isClosed_subset ht ?_
    intro w hw
    have he := report_bound enc D z hz hz' w hw
    exact ⟨⟨fun a x i => (abs_le.mp ((he x).1 a i)).1,fun j x i => (abs_le.mp ((he x).2 j i)).1⟩,
      ⟨fun a x i => (abs_le.mp ((he x).1 a i)).2,fun j x i => (abs_le.mp ((he x).2 j i)).2⟩⟩
  have hs : slice enc D z = report enc D z '' t := by
    ext v
    exact ⟨fun ⟨h,w,e⟩ => ⟨w,by rw [← e] at h;exact h,e⟩,fun ⟨w,h,e⟩ => ⟨e ▸ h,w,e⟩⟩
  rw [hs];exact hk.image (continuous_report enc D z)

end DirectProduct
