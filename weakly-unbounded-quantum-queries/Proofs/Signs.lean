module

public import Proofs.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Walsh signs, real states and elementary estimates. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A W I : Type} [Fintype W] [Fintype I] {q r : ℕ}

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  have := ZMod.val_lt x
  rcases (show x.val = 0 ∨ x.val = 1 by omega) with h|h
  · exact Or.inl (ZMod.val_injective 2 h)
  · exact Or.inr (ZMod.val_injective 2 h)

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [show (1:Bit)+1 = 0 by decide]

theorem bit_double (x : Bit) : x+x = 0 := by rcases bit_cases x with rfl|rfl <;> decide

@[simp] theorem sign_mul (a : Bit) : sign a * sign a = 1 := by
  rw [← sign_add,bit_double,sign_zero]

@[simp] theorem abs_sign (a : Bit) : |sign a| = 1 := by simp [sign];split <;> simp

theorem flip_sign (a b : Bit) (h : a ≠ b) : sign a = -sign b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> simp_all

theorem sign_sum (p : I → Bit) : sign (∑ i, p i) = ∏ i, sign (p i) := by
  suffices ∀ s : Finset I, sign (∑ i ∈ s, p i) = ∏ i ∈ s, sign (p i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]

@[simp] theorem address_mul (x : Cube A) (i : Option A) :
    address x i * address x i = 1 := by cases i <;> simp [address]

theorem phase_cons (x : Cube A) (i : Option A) (p : Path A q) :
    phase (q:=q+1) (Fin.cons i p) x = address x i * phase p x := by
  simp [phase,Fin.prod_univ_succ]

theorem phase_split (x : Cube A) (p : Path A (q+1)) :
    phase p x = address x (p 0) * phase (q:=q) (fun i => p i.succ) x := by
  simp [phase,Fin.prod_univ_succ]

def Gate.id (W : Type) [Fintype W] : Gate W := ⟨LinearMap.id,fun _ _ => rfl⟩

def Gate.diagonal (p : W → Bit) : Gate W where
  act :=
    { toFun := fun u i => sign (p i)*u i
      map_add' := by intro u v;ext i;simp [mul_add]
      map_smul' := by intro r u;ext i;simp;ring }
  preserve := by
    intro u v
    unfold inner
    refine sum_congr rfl fun i _ => ?_
    change sign (p i)*u i*(sign (p i)*v i) = _
    rw [mul_mul_mul_comm,sign_mul,one_mul]

def Gate.thenGate (U V : Gate W) : Gate W :=
  ⟨V.act.comp U.act,fun u v => by rw [LinearMap.comp_apply,LinearMap.comp_apply,
    V.preserve,U.preserve]⟩

theorem inner_comm (u v : W → ℝ) : inner u v = inner v u := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem inner_pos (u : W → ℝ) : 0 ≤ inner u u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem inner_cs (u v : W → ℝ) :
    |inner u v| ≤ Real.sqrt (inner u u) * Real.sqrt (inner v v) := by
  unfold inner
  simp only [← sq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul,sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun i => |u i|) (fun i => |v i|)

theorem inner_sum (c : I → ℝ) (v : I → W → ℝ) (u : W → ℝ) :
    inner (∑ i, c i • v i) u = ∑ i, c i*inner (v i) u := by
  unfold inner
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def unitAt (w : W) : W → ℝ := fun i => if i = w then 1 else 0

@[simp] theorem inner_unit (w : W) (u : W → ℝ) : inner (unitAt w) u = u w := by
  simp [inner,unitAt]

@[simp] theorem unit_norm (w : W) : inner (unitAt w) (unitAt w) = 1 := by
  rw [inner_unit]
  simp [unitAt]

theorem Run.norm {u : Cube A → W → ℝ} (h : Run A W q u) (x : Cube A) :
    inner (u x) (u x) = 1 := by
  induction h with
  | start v hv => exact hv
  | free _ U ih => rw [U.preserve,ih]
  | query _ p ih =>
    refine Eq.trans ?_ ih
    refine sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm,address_mul,one_mul]

theorem Run.pad {u : Cube A → W → ℝ} (h : Run A W q u) (hl : q ≤ r) : Run A W r u := by
  induction r,hl using Nat.le_induction with
  | base => exact h
  | succ r _ ih =>
    simpa [address] using ih.query (fun _ => none)

end WeakQueries
