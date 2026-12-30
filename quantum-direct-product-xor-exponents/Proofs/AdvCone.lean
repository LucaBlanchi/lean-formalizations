module

public import Proofs.AdvLinear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact trace sections of the additive cost cone. The idle direction is slack. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical
variable {X A : Type} [Fintype X] [Fintype A] (enc : X → Cube A) (F : Vec X)

abbrev Resources (X A : Type) := Option A → X → Vec X
abbrev Charges (X : Type) := Kernel X × Vec X

def cutWeight (i : Option A) (x y : X) :=
  (1-F x*F y)/2 * (1-phase (enc x) i*phase (enc y) i)

def chargeMap : (Option A → Kernel X) →ₗ[ℝ] Charges X where
  toFun g := (fun x y => ∑ i,cutWeight enc F i x y*g i x y,fun x => ∑ i,g i x x)
  map_add' u v := by ext <;> simp [mul_add,sum_add_distrib]
  map_smul' c u := by ext <;> simp [mul_sum,mul_left_comm,mul_add]

def charge (w : Resources X A) := chargeMap enc F (fun i => gram (w i))

def mass : Charges X →ₗ[ℝ] ℝ where
  toFun z := ∑ x,z.2 x
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

def unitCost (d : ℝ) := {c : Charges X | mass c ≤ d ∧ ∃ w,charge enc F w = c}

theorem charge_cont : Continuous (charge enc F) := by
  refine (LinearMap.continuous_of_finiteDimensional (chargeMap enc F)).comp
    (f:=fun w : Resources X A => fun i => gram (w i)) ?_
  unfold gram dot
  fun_prop

theorem charge_combo (u v : Resources X A) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ w,charge enc F w = a • charge enc F u + b • charge enc F v := by
  choose w hw using fun i => psd_combo (u i) (v i) ha hb
  refine ⟨w,?_⟩
  unfold charge
  rw [← map_smul,← map_smul,← map_add]
  exact congrArg (chargeMap enc F) (funext hw)

theorem convex_cost (d : ℝ) : Convex ℝ (unitCost enc F d) := by
  rintro x ⟨hx,u,rfl⟩ y ⟨hy,v,rfl⟩ a b ha hb he
  refine ⟨?_,charge_combo enc F u v ha hb⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans (by rw [←add_mul,he,one_mul])

theorem compact_cost (d : ℝ) : IsCompact (unitCost enc F d) := by
  let t := {w : Resources X A | mass (charge enc F w) ≤ d}
  have ht : IsClosed t := isClosed_le ((LinearMap.continuous_of_finiteDimensional mass).comp
    (charge_cont enc F)) continuous_const
  let c : Resources X A := fun _ _ _ => d+1
  have hk : IsCompact t := by
    refine (isCompact_Icc (a:=-c) (b:=c)).of_isClosed_subset ht ?_
    intro w hw
    have hh : ∑ x,∑ i,dot (w i x) (w i x) ≤ d := hw
    have hb (i : Option A) (x y : X) : -(d+1) ≤ w i x y ∧ w i x y ≤ d+1 := by
      have h := (dot_entry (w i x) y).trans
        ((single_le_sum (f:=fun j => dot (w j x) (w j x)) (fun _ _ => dot_nonneg _) (mem_univ i)).trans
          ((single_le_sum (f:=fun a => ∑ j,dot (w j a) (w j a))
            (fun _ _ => sum_nonneg fun _ _ => dot_nonneg _) (mem_univ x)).trans hh))
      constructor <;> nlinarith
    exact ⟨fun i x y => (hb i x y).1,fun i x y => (hb i x y).2⟩
  have hs : unitCost enc F d = charge enc F '' t := by
    ext v
    exact ⟨fun ⟨h,w,e⟩ => ⟨w,by rw [← e] at h;exact h,e⟩,fun ⟨w,h,e⟩ => ⟨e ▸ h,w,e⟩⟩
  rw [hs];exact hk.image (charge_cont enc F)

def atom (i : Option A) (v : Vec X) : Charges X :=
  (fun x y => cutWeight enc F i x y * ray v x y,fun x => v x*v x)

theorem atom_charge [Nonempty X] (i : Option A) (v : Vec X) :
    ∃ w,charge enc F w = atom enc F i v := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let w := fun j => if j=i then unitAt x v else 0
  have he (j) : gram (w j) = if j=i then ray v else 0 := by
    by_cases h : j=i <;>simp [h,w,gram_zero,unit_gram]
  refine ⟨w,Prod.ext ?_ ?_⟩
  · ext a b
    change (∑ j,cutWeight enc F j a b * gram (w j) a b) = _
    simp [he,ite_apply,atom]
  ext a
  change (∑ j,gram (w j) a a) = _
  simp [he,ite_apply,atom,ray]

theorem split_cost [Nonempty X] (c : Charges X) (hc : 0 ≤ mass c)
    (ht : ¬∃ w,charge enc F w = c) :
    ∃ L : Charges X →ₗ[ℝ] ℝ, L c < 0 ∧ ∀ i v,v ≠ 0 → 0 < L (atom enc F i v) := by
  let d := mass c + 1
  have hd : 0 < d := by unfold d;linarith
  obtain ⟨l,u,lt,gt⟩ := geometric_hahn_banach_point_closed (convex_cost enc F d)
    (compact_cost enc F d).isClosed (show c ∉ unitCost enc F d from fun h => ht h.2)
  have hu : u < 0 := by
    have hz : (0:Charges X) ∈ unitCost enc F d := by
      refine ⟨by rw [map_zero];exact hd.le,0,?_⟩
      simp only [charge,Pi.zero_apply,gram_zero]
      exact map_zero _
    simpa using gt 0 hz
  let L : Charges X →ₗ[ℝ] ℝ := l.toLinearMap - (u/d) • mass
  have hL (v : Charges X) : L v = l v - u/d * mass v := rfl
  refine ⟨L,?_,?_⟩
  · rw [hL,sub_neg,div_mul_eq_mul_div,lt_div_iff₀ hd]
    have := mul_lt_mul_of_pos_right lt hd
    unfold d at *
    linarith
  intro i v hv
  obtain ⟨w,hw⟩ := atom_charge enc F i v
  let a := d / dot v v
  have ha := div_pos hd (dot_pos v hv)
  have hm : mass (a • atom enc F i v) = d := by
    rw [map_smul,smul_eq_mul]
    exact div_mul_cancel₀ _ (dot_pos v hv).ne'
  have he : a • atom enc F i v ∈ unitCost enc F d := by
    refine ⟨hm.le,?_⟩
    simpa [hw] using charge_combo enc F w w ha.le (le_refl 0)
  have hl : 0 < L (a • atom enc F i v) := by
    rw [hL,hm,div_mul_cancel₀ _ hd.ne']
    exact sub_pos.mpr (gt _ he)
  rw [map_smul,smul_eq_mul] at hl
  exact pos_of_mul_pos_right hl ha.le

end DirectProduct.Layers
