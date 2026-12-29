module

public import Proofs.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Splitting the sequential sign computation exactly in half. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} 


variable {A W : Type} [Fintype W]

theorem split_run {u v : Cube A → W → ℝ} (hu : Run A W r u) (hv : Run A W (s+q) v) :
    ∃ a b, Run A W (r+q) a ∧ Run A W s b ∧
      ∀ x, inner (u x) (v x) = inner (a x) (b x) := by
  induction q generalizing r u v with
  | zero => exact ⟨_,_,hu,hv,fun _ => rfl⟩
  | succ q ih =>
    obtain ⟨w,p,U,hw,he⟩ := hv.last rfl
    obtain ⟨a,b,ha,hb,h⟩ := ih ((hu.free U.reverse).query p) hw
    rw [show r+(q+1) = r+1+q by omega]
    refine ⟨a,b,ha,hb,fun x => ?_⟩
    rw [← h,he,← U.rev_inner]
    exact sum_congr rfl fun i _ => by dsimp only;ring

theorem pursue (L : Form V) (left right : Fin r → V → A)
    {u : Cube A → V → ℝ} (hu : Run A V q u) :
    ∃ v, Run A V (q+2*r) v ∧
      ∀ x a b c, u x = sign c • unitAt b → L.labels left x a →
      v x = sign ((∑ i, x (right i (acc a i+b))) + c) • unitAt (before a r+b) := by
  suffices ∀ n : ℕ, n ≤ r → ∃ v, Run A V (q+2*n) v ∧
      ∀ x a b c, u x = sign c • unitAt b → L.labels left x a →
      v x = sign (before (fun i => x (right i (acc a i+b))) n + c) • unitAt (before a n+b) by
    simpa [before] using this r le_rfl
  intro n hn
  induction n with
  | zero => exact ⟨_,hu,by simp;intros;assumption⟩
  | succ n ih =>
    let j : Fin r := ⟨n,hn⟩
    obtain ⟨v,hv,he⟩ := ih (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc _ 1 1]
    refine ⟨_,(((hv.free L.walsh).query (fun i => some (left j i))).free L.walsh).query
      (fun i => some (right j i)),?_⟩
    intro x a b c hu' hx
    let d := fun i => x (right i (acc a i+b))
    change (fun i => sign (x (right j i))*L.rotate (v x) (left j) x i) =
      sign (before d (j.val+1) + c) • unitAt (before a (j.val+1)+b)
    rw [he x a b c hu' hx, L.rotate_read _ _ _ _ _ (hx j),before_step d,add_assoc]
    have hd : a j+(before a n+b)=acc a j+b := by rw [acc,before_step,add_assoc]
    rw [hd]
    exact Form.signed_arbitrary _ _ _ _

theorem sequential (L : Form V) (r s : ℕ) :
    ∃ p, adaptive (Addr r s V) (r+s) p ∧ ∀ x a, L.labels addr x a →
      p x = sign (fn L x)*(1/Real.sqrt (Fintype.card V)) := by
  obtain ⟨v,hv,ev⟩ := pursue L (A:=Addr r s V)
    (fun i => addr (.inl (.inl i))) raw (.start (unitAt 0) (unit_norm _))
  obtain ⟨w,hw,ew⟩ := pursue L (fun i : Fin s => addr (.inl (.inr i)))
    (fun i => addr (.inr i)) hv
  rw [show 0+2*r+2*s=(r+s)+(r+s) by omega] at hw
  obtain ⟨u,t,hu,ht,eq⟩ := split_run (.start _ (L.wave_norm 0)) hw
  rw [zero_add] at hu
  refine ⟨_,Mix.pure ⟨V,inferInstance,u,t,hu,ht,rfl⟩,?_⟩
  intro x a ha
  let a₁ := fun i : Fin r => a (.inl (.inl i))
  let a₂ := fun i : Fin s => a (.inl (.inr i))
  have h := ev x a₁ 0 0 (by simp) (fun i => ha (.inl (.inl i)))
  simp only [add_zero] at h
  have he := ew x a₂ _ _ h (fun i => ha (.inl (.inr i)))
  rw [add_comm _ (∑ i : Fin r, _)] at he
  change inner (u x) (t x) = _
  rw [← eq,he,answer ha]
  simp [inner,unitAt,L.wave_value,pref,a₁,a₂,evaluate,later,Function.comp_def,mul_comm]

end WeakQueries.Window
