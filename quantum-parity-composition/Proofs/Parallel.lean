module
public import Proofs.Numerals

public import Proofs.MomentReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A parallel phase register has a fixed mask of at most q addresses
on each basis coordinate. Decisions and two-sided sums of squares are
compared at the level of achievable errors. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A W : Type} [Fintype W] [Fintype A] {q : ℕ} {ε : ℝ} {f : Cube A → Bool}

def batch (s : W → Finset A) (x : Cube A) (v : Vec W) : Vec W :=
  fun w => Code.mask (s w) x * v w

attribute [local instance] ParityComposition.twoAtLeastTwo in
def parallel (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (s : W → Finset A) (a : Vec W) (M : Gate W),
    (∀ i,#(s i) ≤ q) ∧ inner a a = 1 ∧ (∀ u,M.act (M.act u) = u) ∧
    ∀ x,1-2*ε ≤ sign (f x)*inner (batch s x a) (M.act (batch s x a))

def parallelError (f : Cube A → Bool) (q : ℕ) := sInf {ε : ℝ | 0 ≤ ε ∧ parallel f ε q}

def parallelCost (f : Cube A → Bool) := sInf {q | parallel f 0 q}

def squares (p : Vec (Cube A)) (q : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (v : Cube A → Vec I),
    (∀ i, (fun x => v x i) ∈ low A (q+1)) ∧ ∀ x, inner (v x) (v x) = p x

def relaxed (f : Cube A → Bool) (ε : ℝ) (q : ℕ) :=
  ∃ p,squares p q ∧ squares (1-p) q ∧ ∀ x,|p x - (if f x then 1 else 0)| ≤ ε

def sosError (f : Cube A → Bool) (q : ℕ) := sInf {ε : ℝ | 0 ≤ ε ∧ relaxed f ε q}

theorem batch_circuit (s : W → Finset A) (h : ∀ i,#(s i) ≤ q) : Circuit A W q (batch s) := by
  induction q generalizing s with
  | zero =>
    have e (i) : s i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (h i))
    have hh : batch s = fun _ v => v := by ext;simp [batch,e,Code.mask]
    rw [hh];exact .start
  | succ q ih =>
    have rem (i) : ∃ (j : Option A) (u : Finset A),#u ≤ q ∧
        ∀ x,Code.mask (s i) x = letter x j * Code.mask u x := by
      rcases (s i).eq_empty_or_nonempty with e|⟨j,hj⟩
      · exact ⟨none,∅,by simp,fun x => by simp [e,letter]⟩
      refine ⟨some j,(s i).erase j,by rw [card_erase_of_mem hj];have := h i;omega,fun x => ?_⟩
      exact (mul_prod_erase _ (fun j => sign (x j)) hj).symm
    choose p u hu he using rem
    convert (ih u hu).query (Moment.address p) using 1
    ext x v w
    rw [Moment.address_step]
    simp only [batch,he,mul_assoc]

theorem parallel.decision (h : parallel f ε q) : decision f ε q := by
  obtain ⟨I,_,s,a,M,hs,ha,hm,hf⟩ := h
  exact ⟨I,inferInstance,_,a,M,batch_circuit s hs,ha,hm,hf⟩

omit [Fintype A] in
theorem relaxed.exact : relaxed f 0 q ↔ sos f q := by
  constructor
  · rintro ⟨p,h,g,hp⟩ b
    have e (x) : p x = if f x then 1 else 0 := sub_eq_zero.mp (abs_nonpos_iff.mp (hp x))
    cases b
    · obtain ⟨I,_,v,hv,he⟩ := g
      exact ⟨I,inferInstance,v,hv,fun x => by rw [he];cases h : f x <;>simp [e,h]⟩
    rw [funext e] at h;exact h
  intro h
  refine ⟨fun x => if f x then 1 else 0,h true,?_,fun _ => by simp⟩
  obtain ⟨I,_,v,hv,he⟩ := h false
  exact ⟨I,inferInstance,v,hv,fun x => by rw [he];cases h : f x <;>simp [h]⟩

theorem decision.relaxed (h : decision f ε q) : relaxed f ε q := by
  obtain ⟨I,_,U,a,M,hU,ha,_,he⟩ := h
  let p x := (1-inner (U x a) (M.act (U x a)))/2
  let P : Op I := (2:ℝ)⁻¹ • (LinearMap.id + M.act)
  refine ⟨p,⟨I,inferInstance,_,op_low (negative M) (hU.low a),fun x => ?_⟩,
    ⟨I,inferInstance,_,op_low P (hU.low a),fun x => ?_⟩,fun x => ?_⟩
  · unfold p
    rw [negative_eq,scale_left,scale_right,sub_left,sub_right,sub_right,M.preserve,
      hU.norm,ha,symm (M.act _)]
    ring
  · simp only [P,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
      scale_left,scale_right,add_left,add_right,M.preserve,hU.norm,ha,symm (M.act _),
      Pi.sub_apply,Pi.one_apply,p]
    ring
  have hn := pos (U x a - M.act (U x a))
  have hm := pos (U x a + M.act (U x a))
  simp only [add_left,add_right,sub_left,sub_right,M.preserve,hU.norm,ha,symm (M.act _)] at hn hm
  specialize he x
  cases hx : f x <;> simp [hx,p,abs_le] at * <;> constructor <;> linarith

theorem decision_at (h : 0 ≤ ε) : decision f ε q ↔ Q f ε ≤ q := by
  rw [decision_iff,ampl_iff h,Q_half f h]
  omega

omit [Fintype A] in
theorem parallel_fair (f : Cube A → Bool) (q : ℕ) : parallel f (1/2) q := by
  refine ⟨Bool × Unit,inferInstance,fun _ => ∅,basis (true,()),swap _,by simp,
    basis_norm _,swap_twice,fun x => ?_⟩
  have e : batch (fun _ : Bool × Unit => (∅:Finset A)) x (basis (true,())) = basis (true,()) := by
    ext;simp [batch,Code.mask]
  rw [e,basis_left]
  norm_num [swap,basis]

theorem errors_ordered (f : Cube A → Bool) (q : ℕ) :
    sosError f q ≤ error f q ∧ error f q ≤ parallelError f q := by
  have ht := parallel_fair f q
  exact ⟨le_csInf ⟨1/2,by norm_num,ht.decision⟩
    (fun _ h => csInf_le ⟨0,fun _ he => he.1⟩ ⟨h.1,h.2.relaxed⟩),
    le_csInf ⟨1/2,by norm_num,ht⟩
    (fun _ h => csInf_le ⟨0,fun _ he => he.1⟩ ⟨h.1,h.2.decision⟩)⟩

end ParityComposition
