module

public import Proofs.Literal
public import Proofs.Covering

/-! Flipping a fixed subset of input bits preserves each of the
three error curves and all three exact costs. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {f : Cube A → Bool} {q : ℕ} {ε : ℝ}

omit [Fintype A] in
theorem translate_twice (b x : Cube A) : translate b (translate b x) = x := by
  ext;simp [translate]

omit [Fintype A] in
theorem squares.shift {p : Vec (Cube A)} (h : squares p q) (b : Cube A) :
    squares (p ∘ translate b) q := by
  obtain ⟨I,_,v,hv,he⟩ := h
  exact ⟨_,inferInstance,v ∘ translate b,fun i =>
    substitute (translate b) (fun j => Or.inr ⟨j,sign (b j),fun _ => sign_xor _ _⟩) (hv i),
    fun _ => he _⟩

omit [Fintype A] in
theorem relaxed.shift (h : relaxed f ε q) (b : Cube A) : relaxed (f ∘ translate b) ε q := by
  obtain ⟨p,hp,hp',he⟩ := h
  exact ⟨_,hp.shift b,hp'.shift b,fun _ => he _⟩

omit [Fintype A] in
theorem parallel.shift (h : parallel f ε q) (b : Cube A) : parallel (f ∘ translate b) ε q := by
  obtain ⟨W,_,s,a,M,hs,ha,hm,he⟩ := h
  refine ⟨W,inferInstance,s,batch s b a,M,hs,?_,hm,fun x => ?_⟩
  · rw [← ha]
    refine sum_congr rfl fun i _ => ?_
    rw [batch,mul_mul_mul_comm,Code.square,one_mul]
  have e : batch s x (batch s b a) = batch s (translate b x) a := by
    funext w
    simp [batch,translate,Code.mask,sign_xor,prod_mul_distrib,mul_assoc,mul_left_comm]
  rw [e];exact he _

omit [Fintype A] in
theorem shift_equiv (P : (Cube A → Bool) → Prop) (h : ∀ f b,P f → P (f ∘ translate b))
    (f : Cube A → Bool) (b : Cube A) : P (f ∘ translate b) ↔ P f := by
  refine ⟨fun a => ?_,h f b⟩
  simpa [Function.comp_def,translate_twice] using h _ b a

theorem shift_cost (f : Cube A → Bool) (b : Cube A) :
    let g := f ∘ translate b
    sosCost g = sosCost f ∧ Q g 0 = Q f 0 ∧ parallelCost g = parallelCost f ∧
    ∀ q,sosError g q = sosError f q ∧ error g q = error f q ∧ parallelError g q = parallelError f q := by
  have par (ε : ℝ) (q : ℕ) := shift_equiv (fun f : Cube A → Bool => parallel f ε q)
    (fun _ z h => h.shift z) f b
  have rel (ε : ℝ) (q : ℕ) := shift_equiv (fun f : Cube A → Bool => relaxed f ε q)
    (fun _ z h => h.shift z) f b
  have dec (ε : ℝ) (q : ℕ) := shift_equiv (fun f : Cube A → Bool => decision f ε q)
    (fun f z h => by
      have hh : projects f (f ∘ translate z) := ⟨some,z,fun _ => rfl⟩
      exact decision_iff.mpr (hh.amplitude (decision_iff.mp h))) f b
  have so (q : ℕ) : sos (f ∘ translate b) q ↔ sos f q := by rw [← relaxed.exact,rel,relaxed.exact]
  simp only [sosCost,Q,parallelCost,sosError,error,parallelError,so,rel,dec,par,and_self,forall_const]

end ParityComposition
