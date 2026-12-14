module

public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.ExactQuantumComposition
public import AiMath.QuantumCube
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace AiMath.Quantum
open Cslib Cslib.BitString PaperLib.QueryComplexity

/-- Read any prescribed list of pair parities using one standard bit query
per pair. This is a genuine composition of Deutsch readout algorithms. -/
theorem readout_pair_profile {n : ℕ} [NeZero n] (k : ℕ)
    (a b : Fin k→Fin n) :
    ReadoutComputableInMod 2 (fun x : Cube n=>fun j=>x (a j)!=x (b j)) k := by
  induction k with
  | zero =>
    have he : (fun x : Cube n=>fun j : Fin 0=>x (a j)!=x (b j))=(fun _=>fun j : Fin 0=>j.elim0) := by
      funext x j; exact j.elim0
    rw [he]
    exact readoutComputableInMod_const _
  | succ k ih =>
    have hprev := ih (fun j=>a j.castSucc) (fun j=>b j.castSucc)
    have hlast := readoutComputableInMod_xor_of_two_dvd (d:=2) (by decide) (a (Fin.last k)) (b (Fin.last k))
    have hh := hprev.bind (fun (prev : Fin k→Bool)=>hlast.map (fun (last : Bool)=>Fin.snoc (α:=fun _ : Fin (k+1)=>Bool) prev last))
    have he : (fun x : Cube n=>Fin.snoc (α:=fun _ : Fin (k+1)=>Bool) (fun j : Fin k=>x (a j.castSucc)!=x (b j.castSucc))
        (x (a (Fin.last k))!=x (b (Fin.last k))))=(fun x : Cube n=>fun j=>x (a j)!=x (b j)) := by
      funext x j
      refine Fin.lastCases ?_ (fun i=>?_) j <;> simp
    change ReadoutComputableInMod 2 (fun x : Cube n=>Fin.snoc (α:=fun _ : Fin (k+1)=>Bool)
      (fun j : Fin k=>x (a j.castSucc)!=x (b j.castSucc))
      (x (a (Fin.last k))!=x (b (Fin.last k)))) (k+1) at hh
    rwa [he] at hh

noncomputable def agzNAE (n : ℕ) (x : Cube n) : Bool :=
  decide (x≠(fun _=>false) ∧x≠(fun _=>true))

 theorem readout_nae (k : ℕ) : ReadoutComputableInMod 2 (agzNAE (k+1)) k := by
  have hp := readout_pair_profile k (fun _=>Fin.last k) (fun j=>j.castSucc)
  have hh := hp.map (fun y : Fin k→Bool=>decide (∃j,y j=true))
  have he : (fun x : Cube (k+1)=>decide (∃j : Fin k,(x (Fin.last k)!=x j.castSucc)=true))=agzNAE (k+1) := by
    funext x
    apply decide_eq_decide.mpr
    have hb (a b : Bool) : (a != b)=true↔a≠b := by cases a <;> cases b <;> decide
    simp only [hb]
    change (∃j : Fin k,x (Fin.last k)≠x j.castSucc)↔x≠(fun _=>false) ∧x≠(fun _=>true)
    constructor
    · rintro ⟨j,hj⟩
      constructor <;> intro hx <;> subst x <;> exact hj rfl
    · intro hx
      by_contra hn
      have heq : ∀j : Fin k,x j.castSucc=x (Fin.last k) := by
        intro j
        by_contra hj
        exact hn ⟨j,Ne.symm hj⟩
      have hall : ∀i : Fin (k+1),x i=x (Fin.last k) := by
        intro i
        exact Fin.lastCases rfl heq i
      cases hl : x (Fin.last k) with
      | false => exact hx.1 (funext fun i=>(hall i).trans hl)
      | true => exact hx.2 (funext fun i=>(hall i).trans hl)
  change ReadoutComputableInMod 2 (fun x : Cube (k+1)=>decide
    (∃j : Fin k,(x (Fin.last k)!=x j.castSucc)=true)) k at hh
  rwa [he] at hh

#print axioms readout_nae
end AiMath.Quantum
