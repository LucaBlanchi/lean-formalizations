module

public import Proofs.Control
import Mathlib.Tactic.Positivity

/-! Coherent mixtures may use unrelated workspace types. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X A I : Type} [Fintype I] {W : I → Type} [∀ i,Fintype (W i)] {q n : ℕ}

def bundle (a : Vec I) (v : ∀ i, Vec (W i)) (j : Σ i,W i) := a j.1 * v j.1 j.2

theorem bundle_dot (a b : Vec I) (v w : ∀ i, Vec (W i)) :
    dot (bundle a v) (bundle b w) = ∑ i,a i * b i * dot (v i) (w i) := by
  simp only [dot,bundle,Fintype.sum_sigma,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

def branches (G : ∀ i, Gate (W i)) : Gate (Σ i,W i) where
  act := {
    toFun := fun a k => (G k.1).act (fun i => a ⟨k.1,i⟩) k.2
    map_add' := by
      intro a b
      ext k
      rw [show (fun i => (a+b) ⟨k.1,i⟩) = (fun i => a ⟨k.1,i⟩) + (fun i => b ⟨k.1,i⟩) from rfl,map_add];rfl
    map_smul' := by
      intro c a
      ext k
      rw [show (fun i => (c • a) ⟨k.1,i⟩) = c • (fun i => a ⟨k.1,i⟩) from rfl,map_smul];rfl }
  preserve u v := by
    simp only [dot,Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => (G i).preserve (fun j => u ⟨i,j⟩) (fun j => v ⟨i,j⟩)

theorem bundle_pure (a : Vec I) (ha : dot a a = 1) (v : ∀ i,Cube A → Vec (W i))
    (h : ∀ i,Pure A (W i) q (v i)) : Pure A (Σ i,W i) q (fun x => bundle a (fun i => v i x)) := by
  induction q generalizing v with
  | zero =>
    let x : Cube A := fun _ => false
    have e : (fun y => bundle a (fun i => v i y)) = (fun _ : Cube A => bundle a (fun i => v i x)) := by
      ext y j
      exact congrArg (fun w : Vec (W j.1) => a j.1*w j.2) ((h j.1).constant_zero rfl y x)
    rw [e]
    refine .start _ ?_
    rw [bundle_dot]
    simp only [fun i => (h i).norm x,mul_one];exact ha
  | succ q ih =>
    choose u p G hu he using fun i => (h i).last (q:=q) rfl
    convert ((ih u hu).query (fun k => p k.1 k.2)).free (branches G) using 1
    ext x k
    change a k.1*v k.1 x k.2 = (G k.1).act (fun j => phase x (p k.1 j) * (a k.1 * u k.1 x j)) k.2
    have ee : (fun j => phase x (p k.1 j) * (a k.1 * u k.1 x j)) = a k.1 • shift (p k.1) (u k.1) x :=
      funext fun _ => mul_left_comm _ _ _
    rw [he,ee,map_smul];rfl

theorem Transition.average {enc : X → Cube A} {f : I → Word X n → ℝ}
    (h : ∀ i,Transition enc n q (f i)) {a : Vec I} (ha : ∀ i,0 ≤ a i) (hs : 0 < ∑ i,a i) :
    Transition enc n q (fun x => (∑ i,a i * f i x)/(∑ i,a i)) := by
  choose J inst v b hv hb he using h
  let c (i : I) := Real.sqrt (a i / ∑ j,a j)
  have e (i) : c i*c i = a i / ∑ j,a j := Real.mul_self_sqrt (div_nonneg (ha _) hs.le)
  have hc : dot c c = 1 := by
    simp only [dot,e,div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ hs.ne']
  refine ⟨_,inferInstance,_,bundle c b,bundle_pure c hc v hv,?_,?_⟩
  · rw [bundle_dot]
    simp only [hb,mul_one];exact hc
  intro x
  dsimp only
  rw [bundle_dot,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by rw [he,e,div_eq_mul_inv,mul_right_comm]

end DirectProduct
