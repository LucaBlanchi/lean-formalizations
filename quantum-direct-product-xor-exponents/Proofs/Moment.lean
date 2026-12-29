module

public import Proofs.Coherent
public import Proofs.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact duality and exact tensor products for the coherent score. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A U : Type} [Fintype X] [Fintype U]
  {enc : X → Cube A} {τ : Vec X} {z : ℝ} {P : MetricForm X}

theorem dot_bound (a b : Vec X) : (dot a b)^2 ≤ dot a a * dot b b := by
  simpa only [sq,dot] using sum_mul_sq_le_sq_mul_sq univ a b

theorem cohValid.unit_pos (h : cohValid enc τ z P) : 0 ≤ P 1 := by
  have ht := (sq_nonneg _).trans (h.1 1)
  rwa [show ray (1 : Vec X) = 1 by ext; simp [ray]] at ht

theorem cohValid.bound (h : cohValid enc τ z P) : cohValue enc τ z ≤ P 1 := by
  refine csInf_le ⟨0,?_⟩ ⟨_,h,rfl⟩
  rintro _ ⟨_,k,rfl⟩
  exact k.unit_pos

theorem coh_diag (enc : X → Cube A) (τ : Vec X) (hz : z^2 ≤ 1) :
    cohValid enc τ z (dot τ τ • diagCost 1) := by
  constructor
  · intro v
    simpa [diagCost,ray,dot] using dot_bound τ v
  intro i v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (dot_nonneg _)
  simp only [diagCost,LinearMap.coe_mk,AddHom.coe_mk,Pi.one_apply,one_mul,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [ray,toggle,mul_mul_mul_comm (phase _ _) _ (phase _ _),phase_sq,one_mul]
  exact mul_le_of_le_one_left (mul_self_nonneg _) hz

theorem coh_nonneg (enc : X → Cube A) (τ : Vec X) (hz : z^2 ≤ 1) :
    0 ≤ cohValue enc τ z := by
  refine le_csInf ⟨_,_,coh_diag enc τ hz,rfl⟩ ?_
  rintro _ ⟨_,h,rfl⟩
  exact h.unit_pos

def moment (τ : Vec X) (v : X → Vec U) : Vec U := fun i => dot τ (fun x => v x i)

theorem moment_sq (τ : Vec X) (v : X → Vec U) :
    coherent τ (gram v) = dot (moment τ v) (moment τ v) := by
  rw [gram_eval]
  exact sum_congr rfl fun _ _ => by rw [coherent_ray,sq];rfl

theorem coherent_exists [Fintype A] [Nonempty X] {t : ℝ} (hz : 0 < z) (hz' : z < 1)
    (ht : t < cohValue enc τ z) :
    ∃ T : Transfer enc Unit z,t ≤ coherent τ (gram T.u) := by
  have h : ∀ P : MetricForm X, (∀ _ : Unit,∀ v,coherent τ (ray v) ≤ P (ray v)) →
      (∀ i v,z^2 * P (ray (toggle enc i v)) ≤ P (ray v)) → t < P 1 := by
    intro P ha hb
    exact ht.trans_le (cohValid.bound ⟨fun v => by rw [← coherent_ray];exact ha () v,hb⟩)
  obtain ⟨w,he,hu⟩ := generic_flow (D:=fun _ : Unit => coherent τ) hz hz' h
  refine ⟨assembled w he,hu.trans (le_of_eq ?_)⟩
  change (∑ a,coherent τ (gram (w.1 a))) = _
  rw [Fintype.sum_unique]
  congr 1;ext x y
  simp [assembled,gram,dot,Fintype.sum_prod_type]

theorem Transfer.moment_next {n : ℕ} (T : Transfer enc Y z)
    (S : Transfer (codes enc n) (Word Y n) z) :
    coherent (masses τ (n+1)) (gram (T.next S).u) =
      coherent τ (gram T.u) * coherent (masses τ n) (gram S.u) := by
  rw [moment_sq,moment_sq,moment_sq]
  have he : moment (masses τ (n+1)) (T.next S).u =
      tensor (moment τ T.u) (moment (masses τ n) S.u) := by
    ext i
    unfold moment
    rw [weighted_cons]
    change dot τ (fun a => dot (masses τ n)
        (fun x => T.u a i.1 * S.u x i.2)) =
      dot τ (fun x => T.u x i.1) * dot (masses τ n) (fun x => S.u x i.2)
    simp only [dot]
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [he]
  exact dot_product _ _ _ _

theorem Transfer.moment_repeat (T : Transfer enc Y z) (τ : Vec X) (n : ℕ) :
    ∃ S : Transfer (codes enc n) (Word Y n) z,
      coherent (masses τ n) (gram S.u) = (coherent τ (gram T.u))^n := by
  induction n with
  | zero =>
    refine ⟨{Out := Unit,Mem := Empty,o := fun _ => Fin.elim0,j := Empty.elim,
               u := fun _ _ => 1,v := fun _ => Empty.elim,equation := by simp [dot]},?_⟩
    simp [gram,dot,masses,coherent]
  | succ n ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨T.next S,by rw [moment_next,hS,pow_succ']⟩

end DirectProduct
