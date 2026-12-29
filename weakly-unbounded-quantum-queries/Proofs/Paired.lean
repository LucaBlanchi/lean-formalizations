module

public import Proofs.Linearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Running the two triangular computations on disjoint addresses. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {V A : Type} [Fintype V] {m q : ℕ}

def Paired (q : ℕ) (u : Bool → Cube A → V → ℝ) :=
  Sparse A (Bool × V) q (fun x => pair (u false x) (u true x))

theorem Paired.free {u : Bool → Cube A → V → ℝ} (h : Paired q u) (U : Gate V) :
    Paired q (fun t x => U.act (u t x)) := by
  unfold Paired
  simpa only [side_act] using Sparse.free h (sideGate U U)

theorem Paired.ask {u : Bool → Cube A → V → ℝ} (h : Paired q u)
    (e : Tables m × V ↪ A) (j : Fin m) (r : Bool) :
    Paired (q+1) (fun t x i => sign (x (e ((r,t,j),i)))*u t x i) := by
  let p (i : Bool × V) := some (e ((r,!i.1,j),i.2))
  have hp : uniqueActive p := by
    intro i k a hi hk
    have e' := e.injective (Option.some.inj (hi.trans hk.symm))
    simp at e'
    exact Prod.ext e'.1 e'.2
  unfold Paired
  convert Sparse.query h p hp using 1
  ext x i
  rcases i with ⟨t,i⟩
  cases t <;> simp [p,address,pair,both] <;> ring

namespace Form

variable [AddCommGroup V] (L : Form V) (e : Tables m × V ↪ A)

theorem paired_free (n : ℕ) (hn : n ≤ m) :
    ∃ u, Paired (A:=A) (V:=V) (2*n) u ∧ ∀ t x a, L.labels (required e) x a →
      u t x = sign (running e a x t n) • unitAt (before (side a t) n) := by
  induction n with
  | zero =>
    rw [mul_zero]
    exact ⟨fun _ _ => unitAt 0, Sparse.start _ (pair_norm (unit_norm _) (unit_norm _)),
      fun _ _ _ _ => by simp [running]⟩
  | succ n ih =>
    let j : Fin m := ⟨n,hn⟩
    obtain ⟨u,hu,he⟩ := ih (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc _ 1 1]
    refine ⟨_,(((hu.free L.walsh).ask e j false).free L.walsh).ask e j true,?_⟩
    intro t x a hx
    let l := side a t
    let p := required e (t,j)
    let p' := optional e (t,j)
    have z : L.rotate (u t x) p x = sign (running e a x t n) • unitAt (before l (j.val+1)) := by
      rw [he t x a hx,before_step]
      exact L.rotate_read p x (l j) _ _ (hx _)
    change (fun i => sign (x (p' i))*L.rotate (u t x) p x i) =
      sign (running e a x t (j.val+1)) • unitAt (before l (j.val+1))
    have step : running e a x t (j.val+1) = x (p' (before l (j.val+1))) + running e a x t n :=
      before_step (fun i => x (optional e (t,i) (prefixes a (t,i)))) j
    rw [z,step]
    exact signed_arbitrary p' x _ _

theorem sparse_free :
    ∃ p, circuit (2*Fintype.card V) (2*m) p ∧ ∀ x a, L.labels (required e) x a →
      p x = sign (L.freeScore e a x)*(1/Real.sqrt (Fintype.card V)) := by
  obtain ⟨u,hu,he⟩ := L.paired_free e m le_rfl
  refine ⟨fun x => inner (u false x) (L.walsh.act (u true x)),
    ⟨_,inferInstance,_,swapGate V,by simp,Sparse.free hu (sideGate (Gate.id V) L.walsh),swap_twice,?_⟩,?_⟩
  · ext x;rw [side_act,swap_pair];rfl
  intro x a hx
  dsimp only
  rw [he false x a hx,he true x a hx,map_smul,L.free_eq,sign_add,sign_add]
  have aux (c : ℝ) (i : V) (y : V → ℝ) :
      inner (c • unitAt i) y = c*y i := by simp [inner,unitAt]
  rw [aux,Pi.smul_apply,smul_eq_mul]
  change sign (running e a x false m) *
      (sign (running e a x true m)*L.wave _ _) = _
  rw [L.wave_value]
  unfold cross
  ring

end Form
end WeakQueries
