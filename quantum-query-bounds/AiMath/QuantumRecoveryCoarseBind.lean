module

public import AiMath.QuantumRecoveryMatchingBind
public import AiMath.QuantumAECoarseScale

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

/-- A coarse readout may select a known skip or walk child whose own query
count varies with the classical label. Uniformly capped children are padded
before binding. Correctness is needed only on the good coarse event; every
child is an actual normalized program on every oracle input. -/
theorem coarse_cleanup_bind {n T₀ Tchild : ℕ} [NeZero n]
    {X W₀ : Type} [Fintype X] [Fintype W₀]
    (A₀ : ReadoutAlgorithm n 2 W₀ X T₀)
    (Good : Cube n→X→Prop) (target : Cube n→ℕ)
    (δ ε : ℝ) (hε : 0≤ε)
    (hcoarse : ∀x,readoutMass A₀ x (fun z=>¬Good x z)≤δ)
    (hchild : ∀z:X,∃ (W : Type) (_ : Fintype W) (T : ℕ)
      (B : ReadoutAlgorithm n 2 W ℕ T),T≤Tchild ∧
      ∀x,Good x z→ readoutMass B x (fun y=>y≠target x)≤ε) :
    ∃ (W : Type) (_ : Fintype W) (B : ReadoutAlgorithm n 2 W ℕ (T₀+Tchild)),
      ∀x,readoutMass B x (fun y=>y≠target x)≤δ+ε := by
  classical
  choose W hW T C hT hC using hchild
  letI : ∀z,Fintype (W z) :=hW
  have hpadded : ∀z:X,∃ (V : Type) (_ : Fintype V)
      (D : ReadoutAlgorithm n 2 V ℕ Tchild),
      ∀x,Good x z→ readoutMass D x (fun y=>y≠target x)≤ε := by
    intro z
    obtain ⟨V,hV,D,hD⟩:=readout_pad_mass_exists (T':=Tchild) (C z) (hT z)
    refine ⟨V,hV,D,fun x hx=>?_⟩
    rw [hD]
    exact hC z x hx
  choose V hV D hD using hpadded
  letI : ∀z,Fintype (V z) :=hV
  obtain ⟨W',hW',B,hB⟩:=recovery_bind_approx_conditional A₀ V D
    (fun _=>True) Good target δ ε hε (fun x _=>hcoarse x)
    (fun x z _ hz=>hD z x hz)
  exact ⟨W',hW',B,fun x=>hB x trivial⟩

/-- The branch is selected from a stored classical coarse label, never from
unqueried input bits. Both known branch families retain a common cap. -/
theorem coarse_skip_walk_bind {n T₀ Tchild : ℕ} [NeZero n]
    {X W₀ : Type} [Fintype X] [Fintype W₀]
    (A₀ : ReadoutAlgorithm n 2 W₀ X T₀)
    (skip : X→Bool) (Good : Cube n→X→Prop) (target : Cube n→ℕ)
    (δ ε : ℝ) (hε : 0≤ε)
    (hcoarse : ∀x,readoutMass A₀ x (fun z=>¬Good x z)≤δ)
    (hbranches : ∀(b:Bool) (z:X),∃ (W : Type) (_ : Fintype W) (T : ℕ)
      (B : ReadoutAlgorithm n 2 W ℕ T),T≤Tchild ∧
      ∀x,Good x z→skip z=b→ readoutMass B x (fun y=>y≠target x)≤ε) :
    ∃ (W : Type) (_ : Fintype W) (B : ReadoutAlgorithm n 2 W ℕ (T₀+Tchild)),
      ∀x,readoutMass B x (fun y=>y≠target x)≤δ+ε := by
  apply coarse_cleanup_bind A₀ Good target δ ε hε hcoarse
  intro z
  obtain ⟨W,hW,T,B,hT,hB⟩:=hbranches (skip z) z
  exact ⟨W,hW,T,B,hT,fun x hx=>hB x hx rfl⟩

#print axioms coarse_cleanup_bind
#print axioms coarse_skip_walk_bind
end AiMath.Quantum
