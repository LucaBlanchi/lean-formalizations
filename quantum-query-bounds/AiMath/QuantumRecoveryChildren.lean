module

public import AiMath.QuantumRecoveryCapped
public import AiMath.QuantumRecoveryReadoutHelpers

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Cslib.Quantum PaperLib.QueryComplexity AiMath.Quantum.Hamming
attribute [local instance] Classical.propDecidable

noncomputable def recoveryChildBudget (r K J : ℕ) : ℕ :=
  4096*J*Nat.ceil (Real.sqrt ((max K 1:ℝ)*(r:ℝ)))

/-- The selected majority is a classical prefix label. Both children are
actual normalized programs with the same cap, including on inputs violating
the minority promise. Correctness is conditional only on the marked-set size. -/
theorem recovery_count_child_exists {n r : ℕ} (anchor : Fin n) (hr : 0<r)
    (route : Fin r→ Fin n) (K J : ℕ) (majority : Bool) :
    ∃ (W : Type) (_ : Fintype W)
      (B : ReadoutAlgorithm n 2 W ℕ (recoveryChildBudget r K J)),
      ∀x:Cube n,
        (Finset.univ.filter (fun i:Fin r=>x (route i)≠majority)).card≤K→
        readoutMass B x (fun y=>y≠(recoveryColor (x∘route) true).card)≤(1/8:ℝ)^J := by
  classical
  let mark : Bool→ Bool := fun b=>decide (b≠majority)
  obtain ⟨W,hW,T,R,hT,hR⟩ := capped_recovery_readout anchor hr route mark K J
  letI : Fintype W := hW
  let g : Finset (Fin r)→ℕ := fun E=>if majority then r-E.card else E.card
  obtain ⟨W',hW',B,hpad⟩ := readout_pad_mass_exists (T':=recoveryChildBudget r K J) (R.map g) hT
  refine ⟨W',hW',B,?_⟩
  intro x hK
  let S : Finset (Fin r) := Finset.univ.filter (fun i=>x (route i)≠majority)
  have he : Finset.univ.filter (fun i:Fin r=>mark (x (route i)))=S := by
    ext i
    simp [mark,S]
  have hRx := hR x
  dsimp only at hRx
  rw [he] at hRx
  have hgood : g S=(recoveryColor (x∘route) true).card :=
    recovery_count_of_opposite (x∘route) majority
  rw [hpad]
  calc
    _ ≤ readoutMass R x (fun E=>E≠S) :=
      recovery_readout_map_failure R x g S _ hgood
    _ ≤ (1/8:ℝ)^J :=
      (recovery_readout_mass_classical R x (fun E=>E≠S)).trans_le (hRx.2 hK)

 theorem recovery_empty_readout {n : ℕ} (anchor : Fin n) :
    ReadoutComputableInMod 2 (fun _x:Cube n=>(0:ℕ)) 0 := by
  letI : NeZero n := ⟨by have ha:=anchor.isLt; omega⟩
  exact readoutComputableInMod_const 0

/-- Actual one-query zero-threshold branch. The product promise will identify
this bit's value with the whole homogeneous residual input. -/
theorem recovery_zero_threshold_readout {n r : ℕ} (hr : 0<r) (route : Fin r→ Fin n) :
    ReadoutComputableInMod 2
      (fun x:Cube n=>if x (route ⟨0,hr⟩) then r else 0) 1 := by
  exact (readoutComputableInMod_coord (d:=2) (by decide) (route ⟨0,hr⟩)).map
    (fun b=>if b then r else 0)

#print axioms recovery_count_child_exists
#print axioms recovery_empty_readout
#print axioms recovery_zero_threshold_readout
end AiMath.Quantum
