module

public import Proofs.Bias
public import Proofs.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A rank-one terminal test, in place of the diagonal answer tests for search. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A U : Type} [Fintype X] [Fintype U]
  {enc : X → Cube A} {τ : Vec X} {z : ℝ} {P : MetricForm X}

def coherent (τ : Vec X) : MetricForm X where
  toFun H := ∑ x,∑ y,τ x * H x y * τ y
  map_add' _ _ := by simp [mul_add,add_mul,sum_add_distrib]
  map_smul' c _ := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring

theorem coherent_ray (τ v : Vec X) : coherent τ (ray v) = (dot τ v)^2 := by
  simp only [coherent,LinearMap.coe_mk,AddHom.coe_mk,ray,sq,dot]
  rw [sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem coherent_pos (τ : Vec X) : positive (coherent τ) := by
  intro v;rw [coherent_ray];exact sq_nonneg _

theorem cohValid.psd (h : cohValid enc τ z P) : positive (P - coherent τ) := by
  intro v
  rw [LinearMap.sub_apply,coherent_ray]
  exact sub_nonneg.mpr (h.1 v)

theorem cohValid.empty (h : cohValid enc τ z P) (p : Vec X) :
    valid enc (fun _ (_ : Unit) => False) p z P := by
  refine ⟨?_,h.2⟩
  intro a v
  simpa [accepted] using (sq_nonneg _).trans (h.1 v)

theorem coherent_average (τ u v : Vec X) :
    coherent τ (average u v) = dot τ u * dot τ v := by
  have he : ray (u+v) = ray u + ray v + (2:ℝ) • average u v := by
    ext;simp [ray,average];ring
  have eq := congrArg (coherent τ) he
  rw [map_add,map_add,map_smul,smul_eq_mul,coherent_ray,coherent_ray,coherent_ray] at eq
  have hd : dot τ (u+v) = dot τ u + dot τ v := by simp [dot,mul_add,sum_add_distrib]
  rw [hd] at eq
  linarith

omit [Fintype U] in
theorem coherent_reduce (τ : Vec X) (v : U → Vec X) :
    reduce (coherent τ) v = ray (fun i => dot τ (v i)) := by ext;exact coherent_average _ _ _

omit [Fintype X] in
theorem compose_covariance {Q B : MetricForm X} (h : positive (Q-B)) (v : U → Vec X) :
    psd (reduce Q v - reduce B v) := by
  have he : reduce Q v - reduce B v = reduce (Q-B) v := by ext; rfl
  rw [he];exact reduce_psd _ h _

theorem weighted_cons {n : ℕ} (τ : Vec X) (v : Vec (Word X (n+1))) :
    dot (masses τ (n+1)) v = dot τ (fun a => dot (masses τ n) (fun x => v (Fin.cons a x))) := by
  unfold dot
  rw [← (consWords X n).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp [consWords,masses_cons,mul_sum,mul_assoc]

theorem cohValid.nest (h : cohValid enc τ z P) (p : Vec X) (hp : law p)
    {n : ℕ} {Q : MetricForm (Word X n)}
    (k : cohValid (codes enc n) (masses τ n) z Q) :
    cohValid (codes enc (n+1)) (masses τ (n+1)) z (DirectProduct.nest P Q) := by
  refine ⟨?_,nest_switch (h.empty p) hp (k.empty (masses p n))⟩
  intro v
  let u (a : X) (x : Word X n) := v (Fin.cons a x)
  have he := positive_psd (coherent_pos τ) (compose_covariance k.psd u)
  rw [map_sub,coherent_reduce,coherent_ray] at he
  have hP := positive_psd h.psd (reduce_psd Q ((k.empty _).pos (masses_law hp _)) u)
  rw [LinearMap.sub_apply] at hP
  rw [weighted_cons]
  exact (sub_nonneg.mp he).trans (sub_nonneg.mp hP)

theorem coh_iterate (h : cohValid enc τ z P) (p : Vec X) (hp : law p) (n : ℕ) :
    ∃ Q,cohValid (codes enc n) (masses τ n) z Q ∧ Q 1 = (P 1)^n := by
  induction n with
  | zero =>
    refine ⟨scalarForm X,⟨fun v => ?_,fun i => Fin.elim0 i.1⟩,by simp [scalarForm]⟩
    rw [dot,Fintype.sum_unique]
    have he : (default : Word X 0) = Fin.elim0 := Subsingleton.elim _ _
    simp [he,scalarForm,masses,ray,pow_two]
  | succ n ih =>
    obtain ⟨Q,hQ,hq⟩ := ih
    refine ⟨_,h.nest p hp hQ,?_⟩
    rw [DirectProduct.nest,extend_unit,hq,pow_succ]

end DirectProduct
