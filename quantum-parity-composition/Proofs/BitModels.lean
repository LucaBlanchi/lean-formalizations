module
public import Proofs.Numerals

public import Proofs.BitOracle

/-! The two query presentations have equal decision and exact phase
costs. A phase query uses an extra clean answer bit. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {A W : Type} [Fintype W] {q : ℕ}

def bitPhase (f : Cube A → Bool) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A (Bool × W)) (a b : Bool × W → ℂ),
    BitCircuit A W t U ∧ realPart a a = 1 ∧ realPart b b = 1 ∧
    ∀ x,U x a = (sign (f x):ℂ) • b

attribute [local instance] ParityComposition.twoAtLeastTwo in
def bitDecision (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (U : CCircuitFn A (Bool × W))
    (a : Bool × W → ℂ) (M : UnitaryGate (Bool × W)),
    BitCircuit A W t U ∧ realPart a a = 1 ∧ (∀ u, M.act (M.act u) = u) ∧
    ∀ x,1-2*ε ≤ sign (f x)*realPart (U x a) (M.act (U x a))

namespace Answer

def embed : (W → ℂ) →ₗ[ℂ] (Bool × W → ℂ) where
  toFun := fun v i => if i.1 then v i.2 else 0
  map_add' := by intro u v;funext ⟨i,j⟩;cases i <;>simp
  map_smul' := by intro c v;funext ⟨i,j⟩;cases i <;>simp

theorem inner_embed (u v : W → ℂ) : realPart (embed u) (embed v) = realPart u v := by
  simp [embed,realPart,Fintype.sum_prod_type]

def extend (G : UnitaryGate W) : UnitaryGate (Bool × W) where
  act :=
    { toFun := fun u i => G.act (fun j => u (i.1,j)) i.2
      map_add' := by
        intro u v;funext i
        exact congrFun (map_add G.act (fun j => u (i.1,j)) (fun j => v (i.1,j))) _
      map_smul' := by
        intro c u;funext i
        exact congrFun (map_smul G.act c (fun j => u (i.1,j))) _ }
  preserve u v := by
    unfold realPart
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f:=fun i =>
      (u i).re*(v i).re + (u i).im*(v i).im)]
    exact sum_congr rfl fun i _ => G.preserve (fun j => u (i,j)) (fun j => v (i,j))

theorem extend_act (G : UnitaryGate W) (u : W → ℂ) :
    (extend G).act (embed u) = embed (G.act u) := by
  funext ⟨i,j⟩
  cases i
  · exact congrFun (map_zero G.act) j
  rfl

theorem bit_simulate {U : CCircuitFn A W} (h : CCircuit A W q U) :
    ∃ V,BitCircuit A W q V ∧ ∀ x v,V x (embed v) = embed (U x v) := by
  induction h with
  | start => exact ⟨_,.start,fun _ _ => rfl⟩
  | free _ G ih =>
    obtain ⟨V,hV,e⟩ := ih
    exact ⟨_,hV.free (extend G),fun x v => by rw [e,extend_act]⟩
  | query _ p ih =>
    obtain ⟨V,hV,e⟩ := ih
    refine ⟨_,((hV.free (H W)).query p).free (H W),fun x v => ?_⟩
    rw [e,intertwine,H_twice]
    funext ⟨i,j⟩
    cases i <;>simp [embed,addr]

theorem phase_eq (f : Cube A → Bool) (q : ℕ) : bitPhase f q ↔ cphase f q := by
  constructor
  · rintro ⟨W,_,U,a,b,hU,ha,hb,e⟩
    exact ⟨_,inferInstance,U,a,b,standard hU,ha,hb,e⟩
  rintro ⟨W,_,U,a,b,hU,ha,hb,e⟩
  obtain ⟨V,hV,z⟩ := bit_simulate hU
  exact ⟨W,inferInstance,V,embed a,embed b,hV,(inner_embed _ _).trans ha,
    (inner_embed _ _).trans hb,fun x => by rw [z,e,map_smul]⟩

theorem decide_eq (f : Cube A → Bool) (ε : ℝ) (q : ℕ) : bitDecision f ε q ↔ cdecision f ε q := by
  constructor
  · rintro ⟨W,_,U,a,M,hU,ha,hm,e⟩
    exact ⟨_,inferInstance,U,a,M,standard hU,ha,hm,e⟩
  rintro ⟨W,_,U,a,M,hU,ha,hm,e⟩
  obtain ⟨V,hV,z⟩ := bit_simulate hU
  refine ⟨W,inferInstance,V,embed a,extend M,hV,(inner_embed _ _).trans ha,?_,fun x => ?_⟩
  · intro u;funext i;exact congrFun (hm (fun j => u (i.1,j))) _
  rw [z,extend_act,inner_embed]
  exact e x

end Answer
end ParityComposition
