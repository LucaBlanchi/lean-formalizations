module

public import Proofs.Reversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A pure circuit that addresses each bit at most once in each call.
Every such circuit of width at most n fits inside the bit register. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A W D : Type} [Fintype W] [Fintype D] {q r s t : ℕ}

def uniqueActive (p : W → Option A) := ∀ i j a, p i = some a → p j = some a → i=j

inductive Sparse (A W : Type) [Fintype W] : ℕ → (Cube A → W → ℝ) → Prop
  | start (v : W → ℝ) (hv : inner v v = 1) : Sparse A W 0 (fun _ => v)
  | free {q v} (h : Sparse A W q v) (U : Gate W) : Sparse A W q (fun x => U.act (v x))
  | query {q v} (h : Sparse A W q v) (p : W → Option A) (hr : uniqueActive p) :
      Sparse A W (q+1) (fun x w => address x (p w) * v x w)

def circuit (s : ℕ) {A : Type} (q : ℕ) (p : Signal A) :=
  ∃ (W : Type) (_ : Fintype W) (u : Cube A → W → ℝ) (M : Gate W),
    Fintype.card W ≤ s ∧ Sparse A W q u ∧ (∀ y, M.act (M.act y) = y) ∧
    p = fun x => inner (u x) (M.act (u x))

theorem Sparse.run {u : Cube A → W → ℝ} (h : Sparse A W q u) :
    Run A W q u := by
  induction h with
  | start v hv => exact .start v hv
  | free _ U ih => exact ih.free U
  | query _ p _ ih => exact ih.query p

theorem Sparse.register [Fintype A] {u : Cube A → W → ℝ} (h : Sparse A W q u)
    (hw : Fintype.card W ≤ Fintype.card A) : Register A W q u := by
  induction h with
  | start v hv => exact .start v hv
  | free _ U ih => exact ih.free U
  | query _ p hp ih =>
    exact ih.query p ⟨hp,(Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hw⟩

theorem Sparse.pad {u : Cube A → W → ℝ} (h : Sparse A W q u) (hl : q ≤ r) :
    Sparse A W r u := by
  induction r,hl using Nat.le_induction with
  | base => exact h
  | succ r _ ih =>
    simpa [address] using ih.query (fun _ => none) (by simp [uniqueActive])

theorem circuit.register [Fintype A] {p : Signal A} (h : circuit s q p)
    (hw : s ≤ Fintype.card A) : pureRegister A q p := by
  obtain ⟨V,inst,u,M,hv,hu,hm,rfl⟩ := h
  exact ⟨V,inst,u,M,by omega,hu.register (hv.trans hw),hm,rfl⟩

theorem circuit.relax {p : Signal A} (h : circuit s q p) : adaptive A q p := by
  obtain ⟨V,inst,u,M,_,hu,hm,rfl⟩ := h
  exact Mix.pure ⟨V,inst,u,_,hu.run,hu.run.free M,rfl⟩

theorem circuit.enlarge {p : Signal A} (h : circuit s q p) (hs : s ≤ t) (hq : q ≤ r) :
    circuit t r p := by
  obtain ⟨V,inst,u,M,hv,hu,hm,rfl⟩ := h
  exact ⟨V,inst,u,M,hv.trans hs,hu.pad hq,hm,rfl⟩

def stack (u : W → ℝ) (v : D → ℝ) : W ⊕ D → ℝ := Sum.elim u v

theorem stack_inner (u u' : W → ℝ) (v v' : D → ℝ) :
    inner (stack u v) (stack u' v') = inner u u' + inner v v' := by
  simp [inner,stack,Fintype.sum_sum_type]

def stackGate (U : Gate W) (V : Gate D) : Gate (W ⊕ D) where
  act :=
    { toFun := fun u => stack (U.act (u ∘ .inl)) (V.act (u ∘ .inr))
      map_add' := by
        intro u v
        have h {T : Type} (i : T → W ⊕ D) : (u+v) ∘ i = u ∘ i + v ∘ i := rfl
        simp only [h,map_add]
        ext i;cases i <;> rfl
      map_smul' := by
        intro c u
        have h {T : Type} (i : T → W ⊕ D) : (c • u) ∘ i = c • (u ∘ i) := rfl
        simp only [h,map_smul]
        ext i;cases i <;> rfl }
  preserve u v := by
    change inner (stack _ _) (stack _ _) = _
    rw [stack_inner,U.preserve,V.preserve]
    simp [inner,Fintype.sum_sum_type]

theorem stack_act (U : Gate W) (V : Gate D) (u : W → ℝ) (v : D → ℝ) :
    (stackGate U V).act (stack u v) = stack (U.act u) (V.act v) := rfl

theorem stack_twice (U : Gate W) (V : Gate D)
    (hu : ∀ u, U.act (U.act u) = u) (hv : ∀ v, V.act (V.act v) = v)
    (w : W ⊕ D → ℝ) : (stackGate U V).act ((stackGate U V).act w) = w := by
  change (stackGate U V).act (stack (U.act (w ∘ .inl)) (V.act (w ∘ .inr))) = _
  rw [stack_act,hu,hv]
  ext i;cases i <;>rfl

theorem inner_scale (c d : ℝ) (u v : W → ℝ) :
    inner (c • u) (d • v) = c*d*inner u v := by
  simp only [inner,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

end WeakQueries
