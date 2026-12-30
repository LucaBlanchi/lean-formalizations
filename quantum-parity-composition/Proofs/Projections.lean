module

public import Proofs.BlockDegree
public import Proofs.FanoProjection

/-! Signed projections cannot increase a query cost. In particular
substitution of a literal preserves both costs, in both directions. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset Coordinate
open scoped Classical
variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] {q : ℕ}
    {f : Cube A → Bool} {g : Cube B → Bool} {ε : ℝ}

def literal (g : Cube B → Bool) := ∃ i b,∀ x,g x = Bool.xor b (x i)

def assignment (p : A → Option B) (b : A → Bool) (x : Cube B) (i : A) :=
  Bool.xor (b i) ((p i).elim false x)

theorem CCircuit.project {U : CCircuitFn A W} (h : CCircuit A W q U)
    (p : A → Option B) (b : A → Bool) :
    Circuit B (Bool × W) q (fun x z => splitState (U (assignment p b x) (joinState z))) := by
  induction h with
  | start => simp only [split_join];exact .start
  | free _ G ih => exact ih.free G.realify
  | query _ m ih =>
    let k (i : Bool × W) := m i.2
    have e (x : Cube B) (i : Option A) :
        letter (assignment p b x) i = letter b i * letter x (i.bind p) := by
      cases i with
      | none => simp [letter]
      | some j => cases h : p j <;>simp [letter,assignment,sign_xor,h]
    convert (ih.query (Moment.address (fun i => (k i).bind p))).free
      ((Moment.address k).gate b) using 1
    funext x z i
    change _ = (Moment.address k).step b _ i
    simp only [split_mul,Moment.address_step,e,mul_assoc,k]

theorem projects.amplitude {f : Cube A → Bool} {g : Cube B → Bool}
    (h : projects f g) (ha : ParityComposition.amplitude f ε q) :
    ParityComposition.amplitude g ε q := by
  obtain ⟨p,b,e⟩ := h
  obtain ⟨W,_,U,a,c,hU,han,hcn,hf⟩ := ha
  obtain ⟨V,hV,z⟩ := simulate hU
  refine ⟨_,inferInstance,_,splitState (extendState (put A a)),splitState (extendState (put A c)),
    hV.project p b,?_,?_,fun x => ?_⟩
  · rw [splitState_inner,extend_realPart,put_inner,han]
  · rw [splitState_inner,extend_realPart,put_inner,hcn]
  rw [join_split,z,splitState_inner,extend_realPart,put_inner,← e]
  exact hf _

theorem projects.cost (h : projects f g) (p : 0 ≤ ε) : L g ε ≤ L f ε :=
  (ampl_iff p).mp (h.amplitude (ampl_L f p))

namespace Substitution

theorem sign_inj : Function.Injective sign := by
  intro a b h
  cases a <;>cases b <;>norm_num at *


theorem literal_costs (f : Cube A → Bool) (h : literal g) (p : 0 ≤ ε) :
    L (blockCompose f g) ε = L f ε ∧ Q (blockCompose f g) ε = Q f ε := by
  obtain ⟨j,b,h⟩ := h
  have u : projects f (blockCompose f g) := by
    refine ⟨fun i => some (i,j),fun _ => b,fun x => congrArg f (funext fun i => ?_)⟩
    exact (h (fun j => x (i,j))).symm
  have v : projects (blockCompose f g) f := by
    refine ⟨fun i => some i.1,fun _ => b,fun x => congrArg f (funext fun i => ?_)⟩
    simp [h]
  have e := le_antisymm (u.cost p) (v.cost p)
  rw [e,Q_half _ p,Q_half _ p,e]
  exact ⟨rfl,rfl⟩

theorem one_block (g : Cube B → Bool) (p : 0 ≤ ε) :
    L (blockCompose (parity Unit) g) ε = L g ε := by
  have eq (z : Cube (Unit × B)) : blockCompose (parity Unit) g z = g (fun j => z ((),j)) := by
    apply sign_inj;simp [blockCompose,parity_sign]
  have u : projects g (blockCompose (parity Unit) g) :=
    ⟨fun j => some ((),j),fun _ => false,fun x => by simp [eq]⟩
  have v : projects (blockCompose (parity Unit) g) g :=
    ⟨fun j => some j.2,fun _ => false,fun x => by simp [eq]⟩
  exact le_antisymm (u.cost p) (v.cost p)

theorem two_blocks (g : Cube B → Bool) :
    L₀ (xorFn g g) ≤ L₀ (blockCompose (parity Bool) g) := by
  have eq (z : Cube Bool) : parity Bool z = Bool.xor (z true) (z false) := by
    apply sign_inj;simp [parity_sign,sign_xor]
  have h : projects (blockCompose (parity Bool) g) (xorFn g g) := by
    refine ⟨fun j => some (if j.1 then .inl j.2 else .inr j.2),fun _ => false,fun x => ?_⟩
    simp [blockCompose,eq,xorFn,Function.comp_def]
  simpa only [L_zero] using h.cost (le_refl 0)

end Substitution
end ParityComposition
