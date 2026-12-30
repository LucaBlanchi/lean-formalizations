module

public import Proofs.PairSwitch
import Mathlib.Tactic.FinCases

/-! Addressing by pair parities implements the Fano block with nine
queries, plus one per extra parity bit. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Fano
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {k : ℕ}

theorem branch (p : Cube (Fin 3)) (s : Cube (Fin 3) → Fin 7) :
    Clean Unit 1 (k+3) (fun x : Cube (Bits k) =>
      Bool.xor (parity _ p) (Bool.xor (parity _ (x ∘ Sum.inl ∘ Sum.inr : Cube (Fin k)))
        (parity _ (x ∘ Sum.inr ∘ line (s p))))) := by
  let r : Fin k ⊕ Fin 3 → Bits k := Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ line (s p))
  obtain ⟨U,hU,h⟩ := char_circuit (r ∘ finSumFinEquiv.symm)
  let G : Gate Unit := if parity _ p then (idGate Unit).negate else idGate Unit
  refine ⟨_,hU.free G,fun x => ?_⟩
  have he : character (r ∘ finSumFinEquiv.symm) x =
      sign (parity _ (x ∘ Sum.inl ∘ Sum.inr : Cube (Fin k))) *
      sign (parity _ (x ∘ Sum.inr ∘ line (s p))) := by
    rw [parity_sign,parity_sign,character]
    have eq := finSumFinEquiv.symm.prod_comp (fun i : Fin k ⊕ Fin 3 => sign (x (r i)))
    rw [Fintype.prod_sum_type] at eq
    exact eq
  funext j
  cases j
  rw [sign_xor,sign_xor,← he]
  cases e : parity _ p <;>simp [G,e,Gate.negate,idGate,h]

theorem parity_selected (x : Cube (Select k)) :
    parity _ x = Bool.xor (parity _ (select x)) (parity _ (x ∘ Sum.inr : Cube (Fin k))) := by
  have eq : sign (parity _ x) =
      sign (Bool.xor (parity _ (select x)) (parity _ (x ∘ Sum.inr : Cube (Fin k)))) := by
    simp [sign_xor,parity_sign,Fintype.prod_sum_type,Fintype.prod_prod_type,select]
  generalize parity _ x = a at *
  generalize Bool.xor _ _ = b at *
  cases a <;>cases b <;>norm_num at *

theorem phase_upper (k : ℕ) (s : Cube (Fin 3) → Fin 7) : phase (block k s) (9+k) := by
  let i (a : Fin 3) (b : Bool) : Bits k := .inl (.inl (a,b))
  have p (a b : Bool) := switch_pair (i 2 true) (i 2 false) _ _ _
    (branch ![a,b,false] s) (branch ![a,b,true] s)
  have q (a : Bool) := switch_pair (i 1 true) (i 1 false) _ _ _ (p a false) (p a true)
  obtain ⟨U,hU,h⟩ := switch_pair (i 0 true) (i 0 false) _ _ _ (q false) (q true)
  rw [show 9+k=k+3+2+2+2 by omega]
  let v := tensor (basis false) (tensor (basis false) (tensor (basis false) (1 : Vec Unit)))
  have hv : inner v v = 1 := by unfold v;simp [tensor_inner];simp [inner,basis]
  refine ⟨_,inferInstance,U,v,v,hU,hv,hv,fun x => ?_⟩
  · refine (h x).trans (congrArg (fun b => sign b • v) ?_)
    clear h hU p q
    next =>

      rw [block,parity_selected,Bool.xor_assoc]
      let y := select (x ∘ Sum.inl : Cube (Select k))
      have e : y = ![y 0,y 1,y 2] := by funext a;fin_cases a <;>rfl
      change (if y 0 then (if y 1 then (if y 2 then _ else _) else (if y 2 then _ else _))
        else (if y 1 then (if y 2 then _ else _) else (if y 2 then _ else _))) =
        Bool.xor (parity _ y) (Bool.xor _ (parity _ (x ∘ Sum.inr ∘ line (s y))))
      conv_rhs => rw [e]
      cases y 0 <;>cases y 1 <;>cases y 2 <;>rfl

end ParityComposition.Fano
